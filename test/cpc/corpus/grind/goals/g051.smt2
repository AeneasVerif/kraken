(set-logic ALL)
(assert (not (= (+ 1 1) (+ (+ 0 1) 1))))
(check-sat)
(get-proof)
