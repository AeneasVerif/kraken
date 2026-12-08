(set-logic ALL)
(assert (not (= ((_ zero_extend 31) ((_ extract 63 63) (_ bv42 64))) (_ bv0 32))))
(check-sat)
(get-proof)
