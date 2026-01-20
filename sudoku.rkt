;; The first three lines of this file were inserted by DrRacket. They record metadata
;; about the language level of this file in a form that our tools can easily process.
#reader(lib "htdp-intermediate-lambda-reader.ss" "lang")((modname sudoku) (read-case-sensitive #t) (teachpacks ()) (htdp-settings #(#t constructor mixed-fraction #f #t none #f () #t)))
;;
;; ***************************************************
;; Nadan Bakalar (21200517)
;; CS 135 Fall 2025
;; Assignment 10
;; ***************************************************
;;

;; Q1 (a)

(define (all-satisfy? pred matrix)
  (local
    [(define (1d-list-satisfy? pred lst)
       (cond [(empty? lst) true]
             [else
              (and (pred (first lst)) (1d-list-satisfy? pred (rest lst)))]))]
  (cond [(empty? matrix) true]
        [else
         (and (1d-list-satisfy? pred (first matrix)) (all-satisfy? pred (rest matrix)))])))

(check-expect (all-satisfy? integer? '((2 3 4) (5 6 7)))
              true)
(check-expect (all-satisfy? integer? '((2 3 4) (5 six 7)))
              false)
(check-expect (all-satisfy? integer? '((2 3 4) (1 2 (1 2)))) false)

;; Q1 (b)

(define (any-satisfy? pred matrix)
  (not (all-satisfy? (lambda (x) (not (pred x))) matrix)))

(check-expect (any-satisfy? symbol? '((2 3 4) (5 6 7)))
              false)
(check-expect (any-satisfy? symbol? '((2 3 4) (5 six 7)))
              true)

;; Q1 (c)

;; Requires: some value in matrix satisfies the predicate.
(define (find-where pred matrix)
  (local
    
    [(define (contains? pred matrix)
       (cond [(empty? matrix) false]
             [else
              (or (pred (first matrix)) (contains? pred (rest matrix)))]))
     
     (define (index pred lst)
       (cond [(pred (first lst)) 0]
             [else
              (add1 (index pred (rest lst)))]))
     
     (define (find-where?/accum pred matrix col)
       (cond [(empty? matrix)
              'NotFound]
             [(contains? pred (first matrix))
              (cons (index pred (first matrix)) (cons col empty))]
             [else
              (find-where?/accum pred (rest matrix) (add1 col))]))]
     
    (find-where?/accum pred matrix 0)))

(define wherematrix '(( 1 2 3 4 )
                      ( 4 5 (3 6) (1 2) )
                      ( (7) 8 9 () )))
(check-expect (find-where list? wherematrix) '(2 1))
(check-expect (find-where empty? wherematrix) '(3 2))
(check-expect (find-where integer? wherematrix) '(0 0))

;; Q2

(define (loc->puzzle lst n)
  (cond [(empty? lst) empty]
        [(char=? #\? (first lst))
         (cons (build-list n (lambda (x) (add1 x)))
               (loc->puzzle (rest lst) n))]
        [else
         (cons (list (- (char->integer (first lst)) 48)) (loc->puzzle (rest lst) n))]))

(check-expect (loc->puzzle (list #\0 #\1 #\? #\9) 4)
              '((0) (1) (1 2 3 4) (9)))

(define (strings->puzzle lst)
  (cond [(empty? lst) empty]
        [else
         (cons (loc->puzzle (string->list (first lst)) (length (string->list (first lst))))
               (strings->puzzle (rest lst)))]))

(check-expect (strings->puzzle '("???"
                                 "?3?"
                                 "??2"))
              '(( (1 2 3) (1 2 3) (1 2 3) )
                ( (1 2 3) (3) (1 2 3) )
                ( (1 2 3) (1 2 3) (2) )))
(check-expect (strings->puzzle '("??3?"
                                 "??2?"
                                 "?4??"
                                 "????"))
              '(( (1 2 3 4) (1 2 3 4) (3) (1 2 3 4) )
                ( (1 2 3 4) (1 2 3 4) (2) (1 2 3 4) )
                ( (1 2 3 4) (4) (1 2 3 4) (1 2 3 4) )
                ( (1 2 3 4) (1 2 3 4) (1 2 3 4) (1 2 3 4) )))

;; Q3

; check if there are any singles.
  ; if not, then we're done.
  ; otherwise, replace that single with the value. then update corresponding rows and columns.
    ; then do that to the updated puzzle.

; recursively do this process until either puzzle solved or no singles left.

(define (remove-singles puzzle)
  (local
    [(define (contains-singles? puzzle)
       (any-satisfy? (lambda (x) (and (list? x) (= (length x) 1))) puzzle))

     (define (find-single puzzle)
       (find-where (lambda (x) (and (list? x) (= (length x) 1))) puzzle))
     (define (identify-single puzzle pos)
       (local
         [(define (identify-within-row row colnum)
            (cond [(zero? colnum) (first (first row))]
                  [else
                   (identify-within-row (rest row) (sub1 colnum))]))]
         (cond [(zero? (second pos))
                (identify-within-row (first puzzle) (first pos))]
               [else
                (identify-single (rest puzzle) (cons (first pos)
                                                     (cons (sub1 (second pos)) empty)))])))
    
     (define (remove-singles/iteration puzzle pos single)
       (local
         [
          (define (replace-single puzzle pos)
            (local
              [(define (replace-within-row row colnum)
                 (cond [(zero? colnum) (cons (first (first row)) (rest row))]
                       [else
                        (cons (first row) (replace-within-row (rest row) (sub1 colnum)))]))]
              (cond [(zero? (second pos))
                     (cons (replace-within-row (first puzzle) (first pos))
                           (rest puzzle))]
                    [else
                     (cons (first puzzle)
                           (replace-single (rest puzzle)
                                           (cons (first pos)
                                                 (cons (sub1 (second pos)) empty))))])))

          (define (remove-possibility-col puzzle col val)
            (local
              [(define (remove-col/from-row row col val)
                 (cond [(zero? col)
                        (cond [(list? (first row))
                               (cons (filter (lambda (x) (not (= x val))) (first row)) (rest row))]
                              [else
                               (cons (first row) (rest row))])]
                       [else
                        (cons (first row) (remove-col/from-row (rest row) (sub1 col) val))]))]
                     
              (foldr (lambda (x y) (cons (remove-col/from-row x col val) y)) empty puzzle)))

          (define (remove-possibility-row puzzle row val)
            (cond [(zero? row)
                   (cons (foldr (lambda (x y) (cond [(list? x)
                                                     (cons (filter (lambda (z) (not (= z val))) x)
                                                           y)]
                                                    [else
                                                     (cons x y)]))
                                empty
                                (first puzzle))
                         (rest puzzle))]
                  [else
                   (cons (first puzzle) (remove-possibility-row (rest puzzle) (sub1 row) val))]))]
         
         (remove-possibility-row (remove-possibility-col (replace-single puzzle pos)
                                                         (first pos)
                                                         single)
                                 (second pos)
                                 single)))]

    (cond [(contains-singles? puzzle)
           (remove-singles
            (remove-singles/iteration puzzle
                                      (find-single puzzle)
                                      (identify-single puzzle (find-single puzzle))))]
          [else puzzle])))

(check-expect (remove-singles (strings->puzzle '("???"
                                                 "?3?"
                                                 "??2")))
              '((1 2 3)
                (2 3 1)
                (3 1 2)))

(check-expect (remove-singles (strings->puzzle '("??3?"
                                                 "??2?"
                                                 "?4??"
                                                 "????")))
              '(( (1 2 4) (1 2) 3 (1 2 4) )
                ( (1 3 4) (1 3) 2 (1 3 4) )
                ( (2 3) 4 1 (2 3) )
                ( (1 2 3) (1 2 3) 4 (1 2 3) )))

;; Q4

(define (solve-latin sol-cond puzzle)
  (local
    [(define (filled-square? puzzle)
       (all-satisfy? (lambda (x) (integer? x)) puzzle))
     (define (find-unknown puzzle)
       (find-where list? puzzle))

     (define (get-pos puzzle pos)
       (local
         [(define (get-pos/row row colnum)
            (cond [(zero? colnum) (first row)]
                  [else
                   (get-pos/row (rest row) (sub1 colnum))]))]
         (cond [(zero? (second pos))
                (get-pos/row (first puzzle) (first pos))]
               [else
                (get-pos (rest puzzle) (cons (first pos) (cons (sub1 (second pos)) empty)))])))]
    (local
      [(define puzzle/no-singles (remove-singles puzzle))]
      (cond [(filled-square? puzzle/no-singles)
             (cond [(sol-cond puzzle/no-singles)
                    puzzle/no-singles]
                   [else
                    empty])]
            [else
             (local
               [(define trial (solve-latin/trier sol-cond puzzle/no-singles
                                                 (get-pos puzzle/no-singles
                                                          (find-unknown puzzle/no-singles))
                                                 (find-unknown puzzle/no-singles)))]
               (cond [(empty? trial) empty]
                     [else
                      trial]))]))))

(define (solve-latin/trier sol-cond puzzle unknowns pos)
  (local
    [(define (replace-pos puzzle pos val)
       (local
         [(define (replace-row-pos row colnum val)
            (cond [(zero? colnum)
                   (cons val (rest row))]
                  [else
                   (cons (first row) (replace-row-pos (rest row) (sub1 colnum) val))]))]
  
         (cond [(zero? (second pos))
                (cons (replace-row-pos (first puzzle) (first pos) val) (rest puzzle))]
               [else
                (cons (first puzzle)
                      (replace-pos (rest puzzle) (cons (first pos)
                                                       (cons (sub1 (second pos)) empty)) val))])))]
    (cond [(empty? unknowns) empty]
          [else (local
                  [(define trial (replace-pos puzzle pos (list (first unknowns))))]
                  (cond [(empty? (solve-latin sol-cond trial))
                         (solve-latin/trier sol-cond puzzle (rest unknowns) pos)]
                        [else
                         (solve-latin sol-cond trial)]))])))
                  

(define (yes x) true)

(define (diagonal-has-2? p)
  (and (not (empty? p))
       (or (= 2 (first (first p)))
           (diagonal-has-2? (map rest (rest p))))))

(define 23puzzle (strings->puzzle '("???"
                                    "?3?"
                                    "??2")))
(check-expect (solve-latin yes 23puzzle)
              '((1 2 3)
                (2 3 1)
                (3 1 2)))
(define 324puzzle (strings->puzzle '("??3?"
                                     "??2?"
                                     "?4??"
                                     "????")))
(check-expect (solve-latin yes 324puzzle)
              '((1 2 3 4)
                (4 1 2 3)
                (3 4 1 2)
                (2 3 4 1)))

(check-expect (solve-latin diagonal-has-2? 324puzzle)
              '((1 2 3 4)
                (4 3 2 1)
                (2 4 1 3)
                (3 1 4 2)))

;; Q5

(define (sudoku? sol)
  (local
    [(define (unique? lst seen)
       (local [(define (in? element lst)
                 (cond [(empty? lst) false]
                       [(= element (first lst)) true]
                       [else
                        (in? element (rest lst))]))]
         (cond [(empty? lst) true]
               [(in? (first lst) seen)
                false]
               [else
                (unique? (rest lst) (cons (first lst) seen))])))
     (define (sudoku?/alg subsquares)
       (cond [(empty? subsquares) true]
             [(unique? (first subsquares) empty)
              (sudoku?/alg (rest subsquares))]
             [else
              false]))
     (define (get-all-subsquares puzzle)
       (local
         [(define (get-all-subsquares/accum puzzle return-val num)
            (local
              [(define (get-three-subsquares puzzle)
                 (local
                   [(define (get-three-subsquares/accum puzzle return-val num)
                      (local
                        [(define (get-subsquare sol)
                           (local
                             [(define (get-subsquare/accum puzzle return-val num)
                                (local
                                  [(define (split-first-n lst return n)
                                     (cond [(zero? n) return]
                                           [else
                                            (split-first-n (rest lst)
                                                           (list (cons (first lst) (first return))
                                                                 (rest (second return)))
                                                           (sub1 n))]))]
              
                                  (cond [(zero? num)
                                         return-val]
                                        [else
                                         (local [(define split (split-first-n
                                                                (first puzzle)
                                                                (list empty (first puzzle)) 3))]
                                           (get-subsquare/accum (rest puzzle)
                                                                (list (append (first split)
                                                                              (first return-val))
                                                                      (cons (second split)
                                                                            (second return-val)))
                                                                (sub1 num)))])))]
                             (get-subsquare/accum sol (list empty empty) 3)))]
                        (cond [(zero? num) return-val]
                              [else
                               (local [(define square-split
                                         (get-subsquare puzzle))]
                                 (get-three-subsquares/accum (second square-split)
                                                             (cons (first square-split) return-val)
                                                             (sub1 num)))])))]
                   (get-three-subsquares/accum puzzle empty 3)))]
              (cond [(zero? num) return-val]
                    [else
                     (get-all-subsquares/accum (rest (rest (rest puzzle)))
                                               (append (get-three-subsquares puzzle) return-val)
                                               (sub1 num))])))]
         (get-all-subsquares/accum puzzle empty 3)))]
    
    (sudoku?/alg (get-all-subsquares sol))))

(check-expect (sudoku? '((1 2 3 4 5 6 7 8 9)
                         (4 6 5 7 8 9 1 2 3)
                         (7 8 9 1 2 3 4 5 6)
                         (4 5 6 7 8 9 1 2 3)
                         (1 2 3 4 5 6 7 8 9)
                         (7 8 9 1 2 3 4 5 6)
                         (7 8 9 1 2 3 6 5 4)
                         (4 5 6 7 8 9 1 2 3)
                         (3 2 1 4 5 6 7 8 9))) true)

(check-expect (sudoku? '((1 2 3 4 5 6 7 8 9)
                         (4 5 6 7 8 9 1 2 3)
                         (7 8 9 1 2 3 4 5 6)
                         (4 5 6 7 8 9 1 2 3)
                         (1 2 3 4 5 6 7 8 9)
                         (7 8 9 1 2 3 4 5 6)
                         (7 8 9 1 2 3 4 5 7)
                         (4 5 6 7 8 9 1 2 3)
                         (1 2 3 4 5 6 7 8 9))) false)

(solve-latin sudoku? (strings->puzzle '("48?9?2???"
                                        "?93??5?86"
                                        "6??3???1?"
                                        "???5?1?9?"
                                        "????9????"
                                        "?3?2?6???"
                                        "?7???3??5"
                                        "24?1??36?"
                                        "???6?4?27")))
