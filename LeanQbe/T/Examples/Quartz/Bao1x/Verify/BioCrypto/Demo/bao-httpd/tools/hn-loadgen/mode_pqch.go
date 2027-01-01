package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto"
	"crypto/aes"
	"crypto/cipher"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/mlkem"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/x509"
	"encoding/binary"
	"fmt"
	"hash"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const (
	tlsGroupX25519          uint16 = 0x001d
	tlsGroupSecp256r1       uint16 = 0x0017
	tlsGroupX25519MLKEM768  uint16 = 0x11ec
	tlsCipherAES128GCM      uint16 = 0x1301
	tlsCipherAES256GCM      uint16 = 0x1302
	tlsRecordChangeCipher   byte   = 0x14
	tlsRecordAlert          byte   = 0x15
	tlsRecordHandshake      byte   = 0x16
	tlsRecordAppData        byte   = 0x17
	tlsHSClientHello        byte   = 0x01
	tlsHSServerHello        byte   = 0x02
	tlsHSCertificate        byte   = 0x0b
	tlsHSCertificateVerify  byte   = 0x0f
	tlsHSFinished           byte   = 0x14
	tlsHSMessageHash        byte   = 0xfe

	// RFC 8446 §4.2.3 SignatureScheme identifiers
	sigECDSAP256SHA256 uint16 = 0x0403
	sigECDSAP384SHA384 uint16 = 0x0503
	sigECDSAP521SHA512 uint16 = 0x0603
	sigRSAPSSRSASHA256 uint16 = 0x0804
	sigRSAPSSRSASHA384 uint16 = 0x0805
	sigRSAPSSRSASHA512 uint16 = 0x0806
	sigEd25519         uint16 = 0x0807
	sigRSAPSSPSSSHA256 uint16 = 0x0809
	sigRSAPSSPSSSHA384 uint16 = 0x080a
	sigRSAPSSPSSSHA512 uint16 = 0x080b
)

// RFC 8446 §4.1.3 HelloRetryRequest sentinel random.
var hrrMagicRandom = [32]byte{
	0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11,
	0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8, 0x91,
	0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E,
	0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C,
}

type pqClientHello struct {
	record      []byte // full TLS record (5-byte header + handshake msg)
	hsMsg       []byte // handshake message without 5-byte TLS record header
	random      [32]byte
	sessionID   [32]byte
	mlkemDK     *mlkem.DecapsulationKey768
	pqX25519Key *ecdh.PrivateKey
	x25519Key   *ecdh.PrivateKey
	p256Key     *ecdh.PrivateKey
}

func buildPQClientHello(sni string, targetRecordSize int) (*pqClientHello, error) {
	if targetRecordSize > 16384 {
		targetRecordSize = 16384
	}
	dk768, err := mlkem.GenerateKey768()
	if err != nil {
		return nil, fmt.Errorf("mlkem keygen: %w", err)
	}
	pqX25519, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		return nil, fmt.Errorf("x25519 pq keygen: %w", err)
	}
	x25519Key, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		return nil, fmt.Errorf("x25519 keygen: %w", err)
	}
	var rnd, sid [32]byte
	_, _ = rand.Read(rnd[:])
	_, _ = rand.Read(sid[:])

	ch := &pqClientHello{
		random:      rnd,
		sessionID:   sid,
		mlkemDK:     dk768,
		pqX25519Key: pqX25519,
		x25519Key:   x25519Key,
	}
	return encodePQClientHello(ch, sni, targetRecordSize, 0, nil, false)
}

func buildPQClientHello2(sni string, ch1 *pqClientHello, hrrGroup uint16, cookie []byte) (*pqClientHello, error) {
	ch2 := &pqClientHello{
		random:      ch1.random,
		sessionID:   ch1.sessionID,
		mlkemDK:     ch1.mlkemDK,
		pqX25519Key: ch1.pqX25519Key,
		x25519Key:   ch1.x25519Key,
		p256Key:     ch1.p256Key,
	}
	switch hrrGroup {
	case 0, tlsGroupX25519, tlsGroupX25519MLKEM768:
		// Already have valid keys from CH1.
	case tlsGroupSecp256r1:
		if ch2.p256Key == nil {
			k, err := ecdh.P256().GenerateKey(rand.Reader)
			if err != nil {
				return nil, fmt.Errorf("p256 keygen: %w", err)
			}
			ch2.p256Key = k
		}
	default:
		return nil, fmt.Errorf("tls: HRR requested unsupported group %s", groupName(hrrGroup))
	}
	return encodePQClientHello(ch2, sni, 0, hrrGroup, cookie, true)
}

func encodePQClientHello(ch *pqClientHello, sni string, targetRecordSize int, singleGroup uint16, cookie []byte, isCH2 bool) (*pqClientHello, error) {
	// Build extensions buffer.
	var exts bytes.Buffer
	writeExt := func(extType uint16, body []byte) {
		var hdr [4]byte
		binary.BigEndian.PutUint16(hdr[0:2], extType)
		binary.BigEndian.PutUint16(hdr[2:4], uint16(len(body)))
		exts.Write(hdr[:])
		exts.Write(body)
	}

	// 1. SNI (0x0000) — only for DNS hostnames per RFC 6066.
	if sni != "" && net.ParseIP(sni) == nil {
		sniBytes := []byte(sni)
		body := make([]byte, 2+1+2+len(sniBytes))
		binary.BigEndian.PutUint16(body[0:2], uint16(1+2+len(sniBytes)))
		body[2] = 0x00 // host_name
		binary.BigEndian.PutUint16(body[3:5], uint16(len(sniBytes)))
		copy(body[5:], sniBytes)
		writeExt(0x0000, body)
	}

	// 2. supported_versions (0x002b): TLS 1.3 (0x0304)
	writeExt(0x002b, []byte{0x02, 0x03, 0x04})

	// 3. supported_groups (0x000a): X25519MLKEM768 (0x11ec), X25519 (0x001d), secp256r1 (0x0017)
	writeExt(0x000a, []byte{
		0x00, 0x06,
		0x11, 0xec,
		0x00, 0x1d,
		0x00, 0x17,
	})

	// 4. signature_algorithms (0x000d)
	writeExt(0x000d, []byte{
		0x00, 0x0e,
		0x04, 0x03, // ecdsa_secp256r1_sha256
		0x08, 0x04, // rsa_pss_rsae_sha256
		0x04, 0x01, // rsa_pkcs1_sha256 (for certificate chains)
		0x08, 0x07, // ed25519
		0x05, 0x03, // ecdsa_secp384r1_sha384
		0x08, 0x05, // rsa_pss_rsae_sha384
		0x08, 0x06, // rsa_pss_rsae_sha512
	})

	// 5. psk_key_exchange_modes (0x002d): psk_dhe_ke
	writeExt(0x002d, []byte{0x01, 0x01})

	// 6. ALPN (0x0010): http/1.1
	alpnProto := []byte("http/1.1")
	alpnBody := make([]byte, 2+1+len(alpnProto))
	binary.BigEndian.PutUint16(alpnBody[0:2], uint16(1+len(alpnProto)))
	alpnBody[2] = byte(len(alpnProto))
	copy(alpnBody[3:], alpnProto)
	writeExt(0x0010, alpnBody)

	// 6b. cookie (0x002c) if echoed from HelloRetryRequest.
	if len(cookie) > 0 {
		cb := make([]byte, 2+len(cookie))
		binary.BigEndian.PutUint16(cb[0:2], uint16(len(cookie)))
		copy(cb[2:], cookie)
		writeExt(0x002c, cb)
	}

	// 7. key_share (0x0033)
	var ksEntries bytes.Buffer
	var tmp2 [2]byte
	writeShare := func(group uint16, pub []byte) {
		binary.BigEndian.PutUint16(tmp2[:], group)
		ksEntries.Write(tmp2[:])
		binary.BigEndian.PutUint16(tmp2[:], uint16(len(pub)))
		ksEntries.Write(tmp2[:])
		ksEntries.Write(pub)
	}

	if singleGroup == 0 {
		ekBytes := ch.mlkemDK.EncapsulationKey().Bytes()
		pqX25519Pub := ch.pqX25519Key.PublicKey().Bytes()
		pqShare := make([]byte, 0, len(ekBytes)+len(pqX25519Pub))
		pqShare = append(pqShare, ekBytes...)
		pqShare = append(pqShare, pqX25519Pub...)
		writeShare(tlsGroupX25519MLKEM768, pqShare)
		writeShare(tlsGroupX25519, ch.x25519Key.PublicKey().Bytes())
	} else {
		switch singleGroup {
		case tlsGroupX25519MLKEM768:
			ekBytes := ch.mlkemDK.EncapsulationKey().Bytes()
			pqX25519Pub := ch.pqX25519Key.PublicKey().Bytes()
			pqShare := make([]byte, 0, len(ekBytes)+len(pqX25519Pub))
			pqShare = append(pqShare, ekBytes...)
			pqShare = append(pqShare, pqX25519Pub...)
			writeShare(tlsGroupX25519MLKEM768, pqShare)
		case tlsGroupX25519:
			writeShare(tlsGroupX25519, ch.x25519Key.PublicKey().Bytes())
		case tlsGroupSecp256r1:
			writeShare(tlsGroupSecp256r1, ch.p256Key.PublicKey().Bytes())
		default:
			return nil, fmt.Errorf("tls: unsupported key_share group %s", groupName(singleGroup))
		}
	}

	ksBody := make([]byte, 2+ksEntries.Len())
	binary.BigEndian.PutUint16(ksBody[0:2], uint16(ksEntries.Len()))
	copy(ksBody[2:], ksEntries.Bytes())
	writeExt(0x0033, ksBody)

	// Compute fixed ClientHello prefix size before extensions:
	// 5 (record hdr) + 4 (hs hdr) + 2 (legacy_ver) + 32 (random) + 33 (session_id)
	// + 6 (cipher_suites: 2 len + 2 suites) + 2 (comp) + 2 (exts len) = 86 bytes.
	const fixedPrefix = 5 + 4 + 2 + 32 + 33 + 6 + 2 + 2
	curSize := fixedPrefix + exts.Len()
	if targetRecordSize > curSize+4 {
		padLen := targetRecordSize - curSize - 4
		writeExt(0x0015, make([]byte, padLen))
	}

	// Build ClientHello body.
	var body bytes.Buffer
	body.Write([]byte{0x03, 0x03}) // legacy_version TLS 1.2
	body.Write(ch.random[:])
	body.WriteByte(32)
	body.Write(ch.sessionID[:])
	// Cipher suites: TLS_AES_128_GCM_SHA256 (0x1301), TLS_AES_256_GCM_SHA384 (0x1302)
	body.Write([]byte{0x00, 0x04, 0x13, 0x01, 0x13, 0x02})
	// Compression methods: null
	body.Write([]byte{0x01, 0x00})
	// Extensions
	extBytes := exts.Bytes()
	binary.BigEndian.PutUint16(tmp2[:], uint16(len(extBytes)))
	body.Write(tmp2[:])
	body.Write(extBytes)

	bodyBytes := body.Bytes()
	hsMsg := make([]byte, 4+len(bodyBytes))
	hsMsg[0] = tlsHSClientHello
	hsMsg[1] = byte(len(bodyBytes) >> 16)
	hsMsg[2] = byte(len(bodyBytes) >> 8)
	hsMsg[3] = byte(len(bodyBytes))
	copy(hsMsg[4:], bodyBytes)

	if len(hsMsg) > 16384 {
		return nil, fmt.Errorf("tls: ClientHello handshake message %d bytes exceeds 16384-byte TLS record limit", len(hsMsg))
	}
	record := make([]byte, 5+len(hsMsg))
	record[0] = tlsRecordHandshake
	record[1] = 0x03
	if isCH2 {
		record[2] = 0x03 // RFC 8446 §5.1: MUST be 0x0303 for all records after initial ClientHello
	} else {
		record[2] = 0x01 // legacy_record_version = TLS 1.0 for initial ClientHello per RFC 8446 §5.1
	}
	binary.BigEndian.PutUint16(record[3:5], uint16(len(hsMsg)))
	copy(record[5:], hsMsg)

	ch.record = record
	ch.hsMsg = hsMsg
	return ch, nil
}

// writeFragmented splits data into `segments` (>= 2) TCP writes with `delay` between writes.
func writeFragmented(ctx context.Context, conn net.Conn, data []byte, segments int, delay time.Duration) error {
	if segments < 2 {
		segments = 2
	}
	if segments > len(data) {
		segments = len(data)
	}
	chunkSize := len(data) / segments
	offset := 0
	for i := 0; i < segments; i++ {
		end := offset + chunkSize
		if i == segments-1 {
			end = len(data)
		}
		if _, err := conn.Write(data[offset:end]); err != nil {
			return err
		}
		offset = end
		if i < segments-1 && delay > 0 {
			timer := time.NewTimer(delay)
			select {
			case <-timer.C:
			case <-ctx.Done():
				timer.Stop()
				return ctx.Err()
			}
		}
	}
	return nil
}

type parsedServerHello struct {
	CipherSuite uint16
	Version     uint16
	Group       uint16
	KeyExchange []byte
	Cookie      []byte
	IsHRR       bool
	MsgLen      int
}

func parseServerHello(hsMsg []byte) (parsedServerHello, error) {
	var sh parsedServerHello
	if len(hsMsg) < 4+2+32+1 {
		return sh, fmt.Errorf("tls: ServerHello too short (%d bytes)", len(hsMsg))
	}
	if hsMsg[0] != tlsHSServerHello {
		return sh, fmt.Errorf("tls: expected ServerHello (0x02), got 0x%02x", hsMsg[0])
	}
	bodyLen := int(hsMsg[1])<<16 | int(hsMsg[2])<<8 | int(hsMsg[3])
	if bodyLen < 2+32+1 {
		return sh, fmt.Errorf("tls: ServerHello body too short (%d bytes)", bodyLen)
	}
	if len(hsMsg) < 4+bodyLen {
		return sh, fmt.Errorf("tls: truncated ServerHello body")
	}
	sh.MsgLen = 4 + bodyLen
	b := hsMsg[4 : 4+bodyLen]
	pos := 0
	// legacy_version (2)
	pos += 2
	// random (32)
	if bytes.Equal(b[pos:pos+32], hrrMagicRandom[:]) {
		sh.IsHRR = true
	}
	pos += 32
	// legacy_session_id_echo
	sidLen := int(b[pos])
	pos++
	if pos+sidLen+3 > len(b) {
		return sh, fmt.Errorf("tls: malformed ServerHello session_id")
	}
	pos += sidLen
	// cipher_suite (2) + legacy_compression_method (1)
	sh.CipherSuite = binary.BigEndian.Uint16(b[pos : pos+2])
	pos += 3
	if pos+2 > len(b) {
		return sh, fmt.Errorf("tls: ServerHello missing extensions")
	}
	extsLen := int(binary.BigEndian.Uint16(b[pos : pos+2]))
	pos += 2
	if pos+extsLen > len(b) {
		return sh, fmt.Errorf("tls: ServerHello extensions truncated")
	}
	extEnd := pos + extsLen
	for pos+4 <= extEnd {
		extType := binary.BigEndian.Uint16(b[pos : pos+2])
		extLen := int(binary.BigEndian.Uint16(b[pos+2 : pos+4]))
		pos += 4
		if pos+extLen > extEnd {
			return sh, fmt.Errorf("tls: ServerHello extension 0x%04x truncated", extType)
		}
		extData := b[pos : pos+extLen]
		pos += extLen
		switch extType {
		case 0x002b: // supported_versions
			if len(extData) == 2 {
				sh.Version = binary.BigEndian.Uint16(extData)
			}
		case 0x002c: // cookie (RFC 8446 §4.2.2)
			if len(extData) >= 2 {
				cLen := int(binary.BigEndian.Uint16(extData[0:2]))
				if len(extData) == 2+cLen {
					sh.Cookie = append([]byte(nil), extData[2:2+cLen]...)
				}
			}
		case 0x0033: // key_share
			if sh.IsHRR {
				if len(extData) == 2 {
					sh.Group = binary.BigEndian.Uint16(extData[0:2])
				}
			} else if len(extData) >= 4 {
				sh.Group = binary.BigEndian.Uint16(extData[0:2])
				kLen := int(binary.BigEndian.Uint16(extData[2:4]))
				if len(extData) >= 4+kLen {
					sh.KeyExchange = append([]byte(nil), extData[4:4+kLen]...)
				}
			}
		}
	}
	return sh, nil
}

// parseServerCertificateMessage parses a TLS 1.3 RFC 8446 §4.4.2 Certificate handshake message.
func parseServerCertificateMessage(msg []byte) ([]*x509.Certificate, error) {
	if len(msg) < 4 || msg[0] != tlsHSCertificate {
		return nil, fmt.Errorf("tls: invalid Certificate message header")
	}
	bodyLen := int(msg[1])<<16 | int(msg[2])<<8 | int(msg[3])
	if len(msg) != 4+bodyLen {
		return nil, fmt.Errorf("tls: Certificate message length mismatch")
	}
	body := msg[4:]
	if len(body) < 1+3 {
		return nil, fmt.Errorf("tls: Certificate message too short")
	}
	ctxLen := int(body[0])
	if ctxLen != 0 {
		return nil, fmt.Errorf("tls: non-empty server certificate_request_context (%d bytes)", ctxLen)
	}
	listLen := int(body[1])<<16 | int(body[2])<<8 | int(body[3])
	pos := 4
	if pos+listLen != len(body) {
		return nil, fmt.Errorf("tls: Certificate list length mismatch")
	}
	var certs []*x509.Certificate
	for pos < len(body) {
		if pos+3 > len(body) {
			return nil, fmt.Errorf("tls: truncated CertificateEntry length")
		}
		certLen := int(body[pos])<<16 | int(body[pos+1])<<8 | int(body[pos+2])
		pos += 3
		if certLen == 0 || pos+certLen > len(body) {
			return nil, fmt.Errorf("tls: invalid CertificateEntry cert_data length %d", certLen)
		}
		certDER := body[pos : pos+certLen]
		pos += certLen
		if pos+2 > len(body) {
			return nil, fmt.Errorf("tls: truncated CertificateEntry extensions length")
		}
		extLen := int(binary.BigEndian.Uint16(body[pos : pos+2]))
		pos += 2
		if pos+extLen > len(body) {
			return nil, fmt.Errorf("tls: truncated CertificateEntry extensions")
		}
		pos += extLen
		cert, err := x509.ParseCertificate(certDER)
		if err != nil {
			return nil, fmt.Errorf("tls: failed to parse server X.509 certificate: %w", err)
		}
		certs = append(certs, cert)
	}
	if len(certs) == 0 {
		return nil, fmt.Errorf("tls: server sent empty Certificate chain")
	}
	return certs, nil
}

// verifyServerCertificateChain verifies the server leaf certificate against roots (or system roots
// when rootCAs is nil), intermediates, ExtKeyUsageServerAuth, and hostname/IP SAN.
func verifyServerCertificateChain(certs []*x509.Certificate, serverName string, rootCAs *x509.CertPool) error {
	if len(certs) == 0 {
		return fmt.Errorf("tls: empty certificate chain")
	}
	intermediates := x509.NewCertPool()
	for _, ic := range certs[1:] {
		intermediates.AddCert(ic)
	}
	opts := x509.VerifyOptions{
		DNSName:       serverName,
		Intermediates: intermediates,
		Roots:         rootCAs,
		KeyUsages:     []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	if _, err := certs[0].Verify(opts); err != nil {
		return fmt.Errorf("tls: certificate verification failed: %w", err)
	}
	return nil
}

// buildCertVerifySignedMessage constructs the exact RFC 8446 §4.4.3 server CertificateVerify input:
// 64×0x20 || "TLS 1.3, server CertificateVerify\x00" || transcriptHash.
func buildCertVerifySignedMessage(transcriptHash []byte) []byte {
	const contextStr = "TLS 1.3, server CertificateVerify"
	buf := make([]byte, 0, 64+len(contextStr)+1+len(transcriptHash))
	for i := 0; i < 64; i++ {
		buf = append(buf, 0x20)
	}
	buf = append(buf, contextStr...)
	buf = append(buf, 0x00)
	buf = append(buf, transcriptHash...)
	return buf
}

// verifyCertificateVerify verifies a TLS 1.3 RFC 8446 §4.4.3 CertificateVerify message
// against the leaf certificate's public key.
func verifyCertificateVerify(msg []byte, leaf *x509.Certificate, transcriptHash []byte) error {
	if leaf == nil {
		return fmt.Errorf("tls: missing server leaf certificate for CertificateVerify")
	}
	if len(msg) < 4 || msg[0] != tlsHSCertificateVerify {
		return fmt.Errorf("tls: invalid CertificateVerify message header")
	}
	bodyLen := int(msg[1])<<16 | int(msg[2])<<8 | int(msg[3])
	if len(msg) != 4+bodyLen {
		return fmt.Errorf("tls: CertificateVerify length mismatch")
	}
	body := msg[4:]
	if len(body) < 4 {
		return fmt.Errorf("tls: CertificateVerify body too short")
	}
	scheme := binary.BigEndian.Uint16(body[0:2])
	sigLen := int(binary.BigEndian.Uint16(body[2:4]))
	if 4+sigLen != len(body) {
		return fmt.Errorf("tls: CertificateVerify signature length mismatch")
	}
	sig := body[4 : 4+sigLen]
	signed := buildCertVerifySignedMessage(transcriptHash)

	switch scheme {
	case sigECDSAP256SHA256:
		pub, ok := leaf.PublicKey.(*ecdsa.PublicKey)
		if !ok || pub.Curve != elliptic.P256() {
			return fmt.Errorf("tls: CertificateVerify scheme ecdsa_secp256r1_sha256 mismatches leaf key type")
		}
		sum := sha256.Sum256(signed)
		if !ecdsa.VerifyASN1(pub, sum[:], sig) {
			return fmt.Errorf("tls: CertificateVerify ECDSA P-256 signature verification failed")
		}
		return nil

	case sigECDSAP384SHA384:
		pub, ok := leaf.PublicKey.(*ecdsa.PublicKey)
		if !ok || pub.Curve != elliptic.P384() {
			return fmt.Errorf("tls: CertificateVerify scheme ecdsa_secp384r1_sha384 mismatches leaf key type")
		}
		sum := sha512.Sum384(signed)
		if !ecdsa.VerifyASN1(pub, sum[:], sig) {
			return fmt.Errorf("tls: CertificateVerify ECDSA P-384 signature verification failed")
		}
		return nil

	case sigECDSAP521SHA512:
		pub, ok := leaf.PublicKey.(*ecdsa.PublicKey)
		if !ok || pub.Curve != elliptic.P521() {
			return fmt.Errorf("tls: CertificateVerify scheme ecdsa_secp521r1_sha512 mismatches leaf key type")
		}
		sum := sha512.Sum512(signed)
		if !ecdsa.VerifyASN1(pub, sum[:], sig) {
			return fmt.Errorf("tls: CertificateVerify ECDSA P-521 signature verification failed")
		}
		return nil

	case sigRSAPSSRSASHA256, sigRSAPSSPSSSHA256:
		pub, ok := leaf.PublicKey.(*rsa.PublicKey)
		if !ok {
			return fmt.Errorf("tls: CertificateVerify scheme rsa_pss_sha256 mismatches leaf key type")
		}
		sum := sha256.Sum256(signed)
		if err := rsa.VerifyPSS(pub, crypto.SHA256, sum[:], sig, &rsa.PSSOptions{
			SaltLength: rsa.PSSSaltLengthEqualsHash,
			Hash:       crypto.SHA256,
		}); err != nil {
			return fmt.Errorf("tls: CertificateVerify RSA-PSS-SHA256 signature verification failed: %w", err)
		}
		return nil

	case sigRSAPSSRSASHA384, sigRSAPSSPSSSHA384:
		pub, ok := leaf.PublicKey.(*rsa.PublicKey)
		if !ok {
			return fmt.Errorf("tls: CertificateVerify scheme rsa_pss_sha384 mismatches leaf key type")
		}
		sum := sha512.Sum384(signed)
		if err := rsa.VerifyPSS(pub, crypto.SHA384, sum[:], sig, &rsa.PSSOptions{
			SaltLength: rsa.PSSSaltLengthEqualsHash,
			Hash:       crypto.SHA384,
		}); err != nil {
			return fmt.Errorf("tls: CertificateVerify RSA-PSS-SHA384 signature verification failed: %w", err)
		}
		return nil

	case sigRSAPSSRSASHA512, sigRSAPSSPSSSHA512:
		pub, ok := leaf.PublicKey.(*rsa.PublicKey)
		if !ok {
			return fmt.Errorf("tls: CertificateVerify scheme rsa_pss_sha512 mismatches leaf key type")
		}
		sum := sha512.Sum512(signed)
		if err := rsa.VerifyPSS(pub, crypto.SHA512, sum[:], sig, &rsa.PSSOptions{
			SaltLength: rsa.PSSSaltLengthEqualsHash,
			Hash:       crypto.SHA512,
		}); err != nil {
			return fmt.Errorf("tls: CertificateVerify RSA-PSS-SHA512 signature verification failed: %w", err)
		}
		return nil

	case sigEd25519:
		pub, ok := leaf.PublicKey.(ed25519.PublicKey)
		if !ok {
			return fmt.Errorf("tls: CertificateVerify scheme ed25519 mismatches leaf key type")
		}
		if !ed25519.Verify(pub, signed, sig) {
			return fmt.Errorf("tls: CertificateVerify Ed25519 signature verification failed")
		}
		return nil

	default:
		return fmt.Errorf("tls: unsupported or disallowed CertificateVerify signature scheme 0x%04x", scheme)
	}
}

func readTLSRecord(r io.Reader) (byte, [5]byte, []byte, error) {
	var hdr [5]byte
	if _, err := io.ReadFull(r, hdr[:]); err != nil {
		return 0, hdr, nil, err
	}
	recLen := int(binary.BigEndian.Uint16(hdr[3:5]))
	if recLen > 16384+256 {
		return 0, hdr, nil, fmt.Errorf("tls: record too large (%d)", recLen)
	}
	payload := make([]byte, recLen)
	if _, err := io.ReadFull(r, payload); err != nil {
		return 0, hdr, nil, err
	}
	return hdr[0], hdr, payload, nil
}

type tls13CipherState struct {
	aead cipher.AEAD
	iv   [12]byte
	seq  uint64
}

func newTLS13CipherState(h func() hash.Hash, secret []byte, keyLen int) (*tls13CipherState, error) {
	key, err := hkdfExpandLabel(h, secret, "key", nil, keyLen)
	if err != nil {
		return nil, err
	}
	iv, err := hkdfExpandLabel(h, secret, "iv", nil, 12)
	if err != nil {
		return nil, err
	}
	blk, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	aead, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, err
	}
	st := &tls13CipherState{aead: aead}
	copy(st.iv[:], iv)
	return st, nil
}

func (s *tls13CipherState) nonce() [12]byte {
	var n [12]byte
	copy(n[:], s.iv[:])
	var seqBytes [8]byte
	binary.BigEndian.PutUint64(seqBytes[:], s.seq)
	for i := 0; i < 8; i++ {
		n[4+i] ^= seqBytes[i]
	}
	s.seq++
	return n
}

func (s *tls13CipherState) decrypt(hdr [5]byte, ciphertext []byte) (byte, []byte, error) {
	nonce := s.nonce()
	pt, err := s.aead.Open(nil, nonce[:], ciphertext, hdr[:])
	if err != nil {
		return 0, nil, fmt.Errorf("tls: aead decrypt failed: %w", err)
	}
	// Strip trailing zero padding per RFC 8446 §5.4.
	i := len(pt) - 1
	for i >= 0 && pt[i] == 0 {
		i--
	}
	if i < 0 {
		return 0, nil, fmt.Errorf("tls: empty inner plaintext")
	}
	return pt[i], pt[:i], nil
}

func (s *tls13CipherState) encryptRecord(innerType byte, plaintext []byte) []byte {
	inner := make([]byte, len(plaintext)+1)
	copy(inner, plaintext)
	inner[len(plaintext)] = innerType

	ctLen := len(inner) + s.aead.Overhead()
	var hdr [5]byte
	hdr[0] = tlsRecordAppData
	hdr[1] = 0x03
	hdr[2] = 0x03
	binary.BigEndian.PutUint16(hdr[3:5], uint16(ctLen))

	nonce := s.nonce()
	ct := s.aead.Seal(nil, nonce[:], inner, hdr[:])

	rec := make([]byte, 5+len(ct))
	copy(rec[0:5], hdr[:])
	copy(rec[5:], ct)
	return rec
}

func hkdfExpandLabel(h func() hash.Hash, secret []byte, label string, ctx []byte, length int) ([]byte, error) {
	fullLabel := "tls13 " + label
	info := make([]byte, 0, 2+1+len(fullLabel)+1+len(ctx))
	info = append(info, byte(length>>8), byte(length))
	info = append(info, byte(len(fullLabel)))
	info = append(info, fullLabel...)
	info = append(info, byte(len(ctx)))
	info = append(info, ctx...)
	return hkdf.Expand(h, secret, string(info), length)
}

func deriveSecret(h func() hash.Hash, secret []byte, label string, transcriptHash []byte) ([]byte, error) {
	return hkdfExpandLabel(h, secret, label, transcriptHash, h().Size())
}

func groupName(g uint16) string {
	switch g {
	case tlsGroupX25519:
		return "x25519"
	case tlsGroupX25519MLKEM768:
		return "x25519mlkem768"
	case tlsGroupSecp256r1:
		return "secp256r1"
	default:
		return fmt.Sprintf("0x%04x", g)
	}
}

type pqProbeResult struct {
	RecordLen    int
	Group        string
	IsHRR        bool
	StatusCode   int
	BytesRead    uint64
	HandshakeDur time.Duration
	TTFB         time.Duration
	TotalDur     time.Duration
}

func readServerHelloRecord(br *bufio.Reader) ([]byte, error) {
	for {
		recType, _, payload, err := readTLSRecord(br)
		if err != nil {
			return nil, err
		}
		if recType == tlsRecordAlert {
			if len(payload) < 2 {
				return nil, fmt.Errorf("tls: truncated alert record (%d bytes)", len(payload))
			}
			return nil, fmt.Errorf("tls alert level=%d desc=%d", payload[0], payload[1])
		}
		if recType == tlsRecordChangeCipher {
			continue
		}
		if recType != tlsRecordHandshake {
			return nil, fmt.Errorf("tls: expected Handshake record, got 0x%02x", recType)
		}
		return payload, nil
	}
}

func selectCipherSuite(suite uint16) (func() hash.Hash, int, error) {
	switch suite {
	case tlsCipherAES128GCM:
		return sha256.New, 16, nil
	case tlsCipherAES256GCM:
		return sha512.New384, 32, nil
	default:
		return nil, 0, fmt.Errorf("tls: unexpected cipher suite 0x%04x", suite)
	}
}

// doPQFragmentedHandshake performs a raw fragmented ~1.85 KB PQ ClientHello,
// completes the full TLS 1.3 handshake (supporting X25519, X25519MLKEM768, and HRR retry),
// verifies the server Certificate chain (when !cfg.Insecure), CertificateVerify signature (always),
// and server Finished MAC, then sends an encrypted HTTP/1.1 GET and validates the HTTP response.
func doPQFragmentedHandshake(ctx context.Context, cfg *Config) (pqProbeResult, error) {
	var out pqProbeResult
	ch1, err := buildPQClientHello(cfg.SNI, cfg.PQSize)
	if err != nil {
		return out, err
	}
	out.RecordLen = len(ch1.record)

	opStart := time.Now()
	dialer := &net.Dialer{Timeout: cfg.Timeout}
	conn, err := dialer.DialContext(ctx, "tcp", cfg.Addr)
	if err != nil {
		return out, err
	}
	defer conn.Close()
	if tc, ok := conn.(*net.TCPConn); ok {
		_ = tc.SetNoDelay(true)
	}
	deadline := time.Now().Add(cfg.Timeout)
	ctxBound := false
	ctxDeadline, hasCtxDeadline := ctx.Deadline()
	if hasCtxDeadline && ctxDeadline.Before(deadline) {
		deadline = ctxDeadline
		ctxBound = true
	}
	_ = conn.SetDeadline(deadline)
	stopCancel := context.AfterFunc(ctx, func() {
		_ = conn.SetDeadline(time.Now())
	})
	defer stopCancel()

	hsStart := time.Now()
	// Explicitly write the ~1.85 KB PQ ClientHello across 2+ TCP segments with inter-segment delay.
	if err := writeFragmented(ctx, conn, ch1.record, cfg.PQSegments, cfg.PQSegDelay); err != nil {
		return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}

	br := bufio.NewReaderSize(conn, 16*1024)

	sh1Raw, err := readServerHelloRecord(br)
	if err != nil {
		return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}
	sh1, err := parseServerHello(sh1Raw)
	if err != nil {
		return out, err
	}
	sh1Msg := sh1Raw[:sh1.MsgLen]

	activeCH := ch1
	activeSH := sh1
	activeSHMsg := sh1Msg
	var hrrMsg []byte
	var ch2 *pqClientHello

	out.IsHRR = sh1.IsHRR
	out.Group = groupName(sh1.Group)
	if sh1.IsHRR {
		if cfg.Gates.RequirePQNoHRR {
			return out, fmt.Errorf("tls: server sent hello_retry_request instead of accepting offered key_share")
		}
		if sh1.Version != 0x0304 {
			return out, fmt.Errorf("tls: HelloRetryRequest version 0x%04x != TLS 1.3 (0x0304)", sh1.Version)
		}
		if _, _, err := selectCipherSuite(sh1.CipherSuite); err != nil {
			return out, err
		}
		ch2, err = buildPQClientHello2(cfg.SNI, ch1, sh1.Group, sh1.Cookie)
		if err != nil {
			return out, err
		}
		if _, err := conn.Write(ch2.record); err != nil {
			return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
		}
		sh2Raw, err := readServerHelloRecord(br)
		if err != nil {
			return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
		}
		sh2, err := parseServerHello(sh2Raw)
		if err != nil {
			return out, err
		}
		if sh2.IsHRR {
			return out, fmt.Errorf("tls: server sent second hello_retry_request")
		}
		if sh2.CipherSuite != sh1.CipherSuite {
			return out, fmt.Errorf("tls: ServerHello2 cipher suite 0x%04x != HRR 0x%04x", sh2.CipherSuite, sh1.CipherSuite)
		}
		if sh1.Group != 0 && sh2.Group != sh1.Group {
			return out, fmt.Errorf("tls: ServerHello2 group %s != HRR requested group %s", groupName(sh2.Group), groupName(sh1.Group))
		}
		hrrMsg = sh1Msg
		activeCH = ch2
		activeSH = sh2
		activeSHMsg = sh2Raw[:sh2.MsgLen]
		out.Group = groupName(sh2.Group)
	}

	if activeSH.Version != 0x0304 {
		return out, fmt.Errorf("tls: ServerHello version 0x%04x != TLS 1.3 (0x0304)", activeSH.Version)
	}

	// Select hash & AES key length from cipher suite.
	hashFn, keyLen, err := selectCipherSuite(activeSH.CipherSuite)
	if err != nil {
		return out, err
	}

	// Compute shared secret for negotiated key_share (X25519, X25519MLKEM768, or secp256r1 via HRR).
	var sharedSecret []byte
	switch activeSH.Group {
	case tlsGroupX25519:
		if len(activeSH.KeyExchange) != 32 {
			return out, fmt.Errorf("tls: invalid X25519 server key_share len %d", len(activeSH.KeyExchange))
		}
		srvPub, err := ecdh.X25519().NewPublicKey(activeSH.KeyExchange)
		if err != nil {
			return out, fmt.Errorf("tls: invalid X25519 server pubkey: %w", err)
		}
		sharedSecret, err = activeCH.x25519Key.ECDH(srvPub)
		if err != nil {
			return out, fmt.Errorf("tls: x25519 ecdh: %w", err)
		}
	case tlsGroupX25519MLKEM768:
		if len(activeSH.KeyExchange) != mlkem.CiphertextSize768+32 {
			return out, fmt.Errorf("tls: invalid X25519MLKEM768 server key_share len %d", len(activeSH.KeyExchange))
		}
		mlkemSS, err := activeCH.mlkemDK.Decapsulate(activeSH.KeyExchange[:mlkem.CiphertextSize768])
		if err != nil {
			return out, fmt.Errorf("tls: mlkem768 decapsulate: %w", err)
		}
		srvPub, err := ecdh.X25519().NewPublicKey(activeSH.KeyExchange[mlkem.CiphertextSize768:])
		if err != nil {
			return out, fmt.Errorf("tls: invalid hybrid X25519 pubkey: %w", err)
		}
		x25519SS, err := activeCH.pqX25519Key.ECDH(srvPub)
		if err != nil {
			return out, fmt.Errorf("tls: hybrid x25519 ecdh: %w", err)
		}
		sharedSecret = make([]byte, 0, len(mlkemSS)+len(x25519SS))
		sharedSecret = append(sharedSecret, mlkemSS...)
		sharedSecret = append(sharedSecret, x25519SS...)
	case tlsGroupSecp256r1:
		if activeCH.p256Key == nil {
			return out, fmt.Errorf("tls: server selected secp256r1 without client key_share")
		}
		srvPub, err := ecdh.P256().NewPublicKey(activeSH.KeyExchange)
		if err != nil {
			return out, fmt.Errorf("tls: invalid secp256r1 server pubkey: %w", err)
		}
		sharedSecret, err = activeCH.p256Key.ECDH(srvPub)
		if err != nil {
			return out, fmt.Errorf("tls: secp256r1 ecdh: %w", err)
		}
	default:
		return out, fmt.Errorf("tls: server selected unsupported group %s", out.Group)
	}

	// RFC 8446 §4.4.1 & §7.1 Key Schedule.
	transcript := hashFn()
	if hrrMsg != nil {
		// Synthetic message_hash(ClientHello1) || HRR || ClientHello2 || ServerHello2
		ch1Hash := hashFn()
		ch1Hash.Write(ch1.hsMsg)
		ch1Digest := ch1Hash.Sum(nil)
		transcript.Write([]byte{tlsHSMessageHash, 0x00, 0x00, byte(len(ch1Digest))})
		transcript.Write(ch1Digest)
		transcript.Write(hrrMsg)
		transcript.Write(ch2.hsMsg)
		transcript.Write(activeSHMsg)
	} else {
		transcript.Write(ch1.hsMsg)
		transcript.Write(activeSHMsg)
	}
	trCHSH := transcript.Sum(nil)

	hashSize := transcript.Size()
	zeroKey := make([]byte, hashSize)
	emptyHash := hashFn().Sum(nil)

	earlySecret, err := hkdf.Extract(hashFn, zeroKey, zeroKey)
	if err != nil {
		return out, err
	}
	derived1, err := deriveSecret(hashFn, earlySecret, "derived", emptyHash)
	if err != nil {
		return out, err
	}
	handshakeSecret, err := hkdf.Extract(hashFn, sharedSecret, derived1)
	if err != nil {
		return out, err
	}
	cHsTraffic, err := deriveSecret(hashFn, handshakeSecret, "c hs traffic", trCHSH)
	if err != nil {
		return out, err
	}
	sHsTraffic, err := deriveSecret(hashFn, handshakeSecret, "s hs traffic", trCHSH)
	if err != nil {
		return out, err
	}

	srvHsCipher, err := newTLS13CipherState(hashFn, sHsTraffic, keyLen)
	if err != nil {
		return out, err
	}
	cliHsCipher, err := newTLS13CipherState(hashFn, cHsTraffic, keyLen)
	if err != nil {
		return out, err
	}

	// Decrypt server handshake flight until Finished (0x14), verifying:
	//  - X.509 Certificate chain & hostname/SAN (when !cfg.Insecure)
	//  - TLS 1.3 CertificateVerify signature against leaf cert pubkey (ALWAYS, even when cfg.Insecure)
	//  - Server Finished HMAC over handshake transcript
	var hsBuf []byte
	var serverCerts []*x509.Certificate
	verifiedCertVerify := false
	gotServerFinished := false
	for !gotServerFinished {
		recType, hdr, payload, err := readTLSRecord(br)
		if err != nil {
			return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
		}
		if recType == tlsRecordChangeCipher {
			continue
		}
		if recType == tlsRecordAlert {
			if len(payload) < 2 {
				return out, fmt.Errorf("tls: truncated alert record (%d bytes)", len(payload))
			}
			return out, fmt.Errorf("tls alert level=%d desc=%d", payload[0], payload[1])
		}
		if recType != tlsRecordAppData {
			return out, fmt.Errorf("tls: expected encrypted handshake record (0x17), got 0x%02x", recType)
		}
		innerType, pt, err := srvHsCipher.decrypt(hdr, payload)
		if err != nil {
			return out, err
		}
		if innerType == tlsRecordAlert {
			if len(pt) < 2 {
				return out, fmt.Errorf("tls: truncated inner alert (%d bytes)", len(pt))
			}
			return out, fmt.Errorf("tls alert level=%d desc=%d", pt[0], pt[1])
		}
		if innerType != tlsRecordHandshake {
			return out, fmt.Errorf("tls: unexpected inner type 0x%02x during handshake", innerType)
		}
		hsBuf = append(hsBuf, pt...)

		for len(hsBuf) >= 4 {
			msgType := hsBuf[0]
			msgLen := int(hsBuf[1])<<16 | int(hsBuf[2])<<8 | int(hsBuf[3])
			if len(hsBuf) < 4+msgLen {
				break
			}
			msg := hsBuf[:4+msgLen]
			hsBuf = hsBuf[4+msgLen:]

			switch msgType {
			case tlsHSCertificate:
				if len(serverCerts) > 0 {
					return out, fmt.Errorf("tls: duplicate server Certificate message")
				}
				certs, err := parseServerCertificateMessage(msg)
				if err != nil {
					return out, err
				}
				if !cfg.Insecure {
					verifyName := cfg.SNI
					if verifyName == "" {
						verifyName, _, _ = net.SplitHostPort(cfg.Addr)
					}
					if err := verifyServerCertificateChain(certs, verifyName, cfg.RootCAs); err != nil {
						return out, err
					}
				}
				serverCerts = certs
				transcript.Write(msg)

			case tlsHSCertificateVerify:
				if len(serverCerts) == 0 {
					return out, fmt.Errorf("tls: received CertificateVerify before Certificate")
				}
				if verifiedCertVerify {
					return out, fmt.Errorf("tls: duplicate CertificateVerify message")
				}
				// Verify signature over transcript hash BEFORE CertificateVerify (RFC 8446 §4.4.3).
				if err := verifyCertificateVerify(msg, serverCerts[0], transcript.Sum(nil)); err != nil {
					return out, err
				}
				verifiedCertVerify = true
				transcript.Write(msg)

			case tlsHSFinished:
				if len(serverCerts) == 0 || !verifiedCertVerify {
					return out, fmt.Errorf("tls: server Finished received without verified Certificate and CertificateVerify")
				}
				// Verify server Finished HMAC over transcript BEFORE Server Finished.
				srvFinKey, err := hkdfExpandLabel(hashFn, sHsTraffic, "finished", nil, hashSize)
				if err != nil {
					return out, err
				}
				mac := hmac.New(hashFn, srvFinKey)
				mac.Write(transcript.Sum(nil))
				expected := mac.Sum(nil)
				if !hmac.Equal(msg[4:], expected) {
					return out, fmt.Errorf("tls: server Finished MAC mismatch (transcript over fragmented PQ ClientHello diverged)")
				}
				transcript.Write(msg)
				gotServerFinished = true

			default:
				transcript.Write(msg)
			}
			if gotServerFinished {
				break
			}
		}
	}

	// Derive application traffic secrets and send Client Finished.
	trSF := transcript.Sum(nil)
	derived2, err := deriveSecret(hashFn, handshakeSecret, "derived", emptyHash)
	if err != nil {
		return out, err
	}
	masterSecret, err := hkdf.Extract(hashFn, zeroKey, derived2)
	if err != nil {
		return out, err
	}
	cAppTraffic, err := deriveSecret(hashFn, masterSecret, "c ap traffic", trSF)
	if err != nil {
		return out, err
	}
	sAppTraffic, err := deriveSecret(hashFn, masterSecret, "s ap traffic", trSF)
	if err != nil {
		return out, err
	}

	cliAppCipher, err := newTLS13CipherState(hashFn, cAppTraffic, keyLen)
	if err != nil {
		return out, err
	}
	srvAppCipher, err := newTLS13CipherState(hashFn, sAppTraffic, keyLen)
	if err != nil {
		return out, err
	}

	cliFinKey, err := hkdfExpandLabel(hashFn, cHsTraffic, "finished", nil, hashSize)
	if err != nil {
		return out, err
	}
	cliMac := hmac.New(hashFn, cliFinKey)
	cliMac.Write(trSF)
	cliVerifyData := cliMac.Sum(nil)

	cliFinMsg := make([]byte, 4+len(cliVerifyData))
	cliFinMsg[0] = tlsHSFinished
	cliFinMsg[3] = byte(len(cliVerifyData))
	copy(cliFinMsg[4:], cliVerifyData)

	finRec := cliHsCipher.encryptRecord(tlsRecordHandshake, cliFinMsg)
	if _, err := conn.Write(finRec); err != nil {
		return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}
	out.HandshakeDur = time.Since(hsStart)

	// Send encrypted HTTP/1.1 GET over the PQ-negotiated TLS 1.3 connection.
	httpReq := formatHTTPRequest(cfg.HostHeader, RequestSpec{
		Method:    "GET",
		Path:      cfg.Path,
		AcceptEnc: "br",
		KeepAlive: false,
	})
	appRec := cliAppCipher.encryptRecord(tlsRecordAppData, []byte(httpReq))
	if _, err := conn.Write(appRec); err != nil {
		return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
	}

	// Read encrypted server application response (skipping post-handshake NewSessionTicket records).
	var respBuf bytes.Buffer
	gotFirstAppByte := false
	for {
		recType, hdr, payload, err := readTLSRecord(br)
		if err != nil {
			if err == io.EOF && respBuf.Len() > 0 {
				break
			}
			return out, mapCtxDeadlineErr(ctx, ctxBound, ctxDeadline, err)
		}
		if recType == tlsRecordChangeCipher {
			continue
		}
		if recType == tlsRecordAlert {
			if len(payload) < 2 {
				return out, fmt.Errorf("tls: truncated alert record (%d bytes)", len(payload))
			}
			if payload[1] == 0 { // close_notify
				break
			}
			return out, fmt.Errorf("tls alert level=%d desc=%d", payload[0], payload[1])
		}
		if recType != tlsRecordAppData {
			continue
		}
		innerType, pt, err := srvAppCipher.decrypt(hdr, payload)
		if err != nil {
			return out, err
		}
		if innerType == tlsRecordHandshake {
			// Post-handshake NewSessionTicket — ignore.
			continue
		}
		if innerType == tlsRecordAlert {
			if len(pt) < 2 {
				return out, fmt.Errorf("tls: truncated inner alert (%d bytes)", len(pt))
			}
			if pt[1] == 0 { // close_notify
				break
			}
			return out, fmt.Errorf("tls alert level=%d desc=%d", pt[0], pt[1])
		}
		if innerType == tlsRecordAppData && len(pt) > 0 {
			if !gotFirstAppByte {
				out.TTFB = time.Since(opStart)
				gotFirstAppByte = true
			}
			respBuf.Write(pt)
			// Stop early once we have a complete HTTP response (handles servers that keep socket open briefly).
			if bytes.Contains(respBuf.Bytes(), []byte("\r\n\r\n")) {
				if resp, parseErr := http.ReadResponse(bufio.NewReader(bytes.NewReader(respBuf.Bytes())), &http.Request{Method: "GET"}); parseErr == nil {
					if resp.ContentLength >= 0 {
						bodyBytes, readErr := io.ReadAll(resp.Body)
						_ = resp.Body.Close()
						if readErr == nil && int64(len(bodyBytes)) == resp.ContentLength {
							break
						}
					} else if len(resp.TransferEncoding) > 0 {
						_, readErr := io.Copy(io.Discard, resp.Body)
						_ = resp.Body.Close()
						if readErr == nil {
							break
						}
					} else {
						_ = resp.Body.Close()
					}
				}
			}
		}
	}

	if respBuf.Len() == 0 {
		return out, fmt.Errorf("eof: no HTTP response received after PQ handshake")
	}
	resp, err := http.ReadResponse(bufio.NewReader(bytes.NewReader(respBuf.Bytes())), &http.Request{Method: "GET"})
	if err != nil {
		return out, fmt.Errorf("http parse error after PQ handshake: %w", err)
	}
	bodyN, copyErr := io.Copy(io.Discard, resp.Body)
	_ = resp.Body.Close()
	if copyErr != nil {
		return out, fmt.Errorf("http body read error after PQ handshake: %w", copyErr)
	}
	if resp.ContentLength >= 0 && bodyN != resp.ContentLength {
		return out, fmt.Errorf("http body length mismatch after PQ handshake: got %d bytes, want Content-Length %d", bodyN, resp.ContentLength)
	}

	out.StatusCode = resp.StatusCode
	out.BytesRead = uint64(bodyN)
	out.TotalDur = time.Since(opStart)
	return out, nil
}

// RunPQCH executes fragmented ~1.85 KB PQ ClientHello handshakes over raw TCP.
func RunPQCH(ctx context.Context, cfg *Config) (*WorkerMetrics, error) {
	var (
		runCtx context.Context
		cancel context.CancelFunc
	)
	if cfg.PQCount > 0 {
		runCtx, cancel = context.WithCancel(ctx)
	} else {
		runCtx, cancel = context.WithTimeout(ctx, cfg.Duration)
	}
	defer cancel()

	pacer := StartPacer(runCtx, cfg.Rate, max(cfg.Concurrency*2, 32))
	var remaining atomic.Int64
	if cfg.PQCount > 0 {
		remaining.Store(int64(cfg.PQCount))
	}

	workers := cfg.Concurrency
	if cfg.PQCount > 0 && workers > cfg.PQCount {
		workers = cfg.PQCount
	}
	perWorker := make([]*WorkerMetrics, workers)
	var wg sync.WaitGroup
	wg.Add(workers)

	for i := 0; i < workers; i++ {
		wm := NewWorkerMetrics()
		perWorker[i] = wm
		go func(m *WorkerMetrics) {
			defer wg.Done()
			for {
				if cfg.PQCount > 0 {
					if remaining.Add(-1) < 0 {
						return
					}
				} else if runCtx.Err() != nil {
					return
				}
				if pacer != nil {
					if _, ok := <-pacer; !ok {
						return
					}
				}

				res, err := doPQFragmentedHandshake(runCtx, cfg)
				if res.RecordLen > 0 {
					m.PQRecordLen = res.RecordLen
				}
				if res.IsHRR {
					m.PQHRRCount++
				}
				if res.Group != "" {
					m.PQGroups[res.Group]++
				}
				if err != nil {
					if cfg.PQCount == 0 && isContextDone(runCtx, err) {
						m.ShutdownAborted++
						return
					}
					m.RecordErr("pq_fragmented_ch", err)
					continue
				}
				m.RecordHandshake(res.HandshakeDur, false)
				if cfg.Gates.RequirePQGroup != "" && cfg.Gates.RequirePQGroup != "any" &&
					!strings.EqualFold(res.Group, cfg.Gates.RequirePQGroup) {
					m.RecordErr("pq_fragmented_ch", fmt.Errorf("tls: negotiated group %s, required %s", res.Group, cfg.Gates.RequirePQGroup))
					continue
				}
				if res.StatusCode >= 200 && res.StatusCode < 400 {
					m.RecordOK("pq_fragmented_ch", res.StatusCode, res.TTFB, res.TotalDur, res.BytesRead)
				} else {
					m.StatusCodes[res.StatusCode]++
					m.RecordErr("pq_fragmented_ch", fmt.Errorf("status %d", res.StatusCode))
				}
			}
		}(wm)
	}

	wg.Wait()
	total := NewWorkerMetrics()
	for _, wm := range perWorker {
		total.Merge(wm)
	}
	return total, nil
}
