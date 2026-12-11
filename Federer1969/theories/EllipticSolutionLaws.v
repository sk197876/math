(** Federer (1969), 5.2.11, p. 548: the laws of the elementary solution
    E: for x in R^m ~ {0} and 0 < t in R
      E(-x) = E(x),
      E(t x) = t^(2-m) E(x)                    if m > 2,
      D E(t x) = t^(1-m) D E(x)                 if m > 1,
    stated for all iterated partial derivatives: if r + m > 2, then
      D_(i_1) ... D_(i_r) E(t x) = t^(2-m-r) D_(i_1) ... D_(i_r) E(x),
      D_(i_1) ... D_(i_r) E(-x) = (-1)^r D_(i_1) ... D_(i_r) E(x).
    They follow from H(-x) = H(x), the essential homogeneity of H of
    degree 3 or 2 (5.2.9, p. 545) and 5.2.7, p. 541, since the
    derivatives of E are combinations of derivatives of H of order
    r + m + 1, respectively r + m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormPartialDerivative NormIteratedDirectionalUP SphereIntegralOpenClass
  RealPower EssentialHomogeneityUP SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticSymbolProfile EllipticSymbolInverse
  EllipticKernelProfile EllipticKernelH LaplacianOperator CoordinatePartials
  EssentialCoordinatePartials EllipticElementarySolution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [laplacian_words_size]: the words of Lap^j have length
    2j, Federer 5.2.10, p. 545. *)
Lemma laplacian_words_size (m j : nat) (w : seq 'I_m) :
  w \in laplacian_words m j -> size w = j.*2.
Proof.
elim: j w=> [|j ih] w /=; first by rewrite inE=> /eqP ->.
case/allpairsP=> [[w' i] [hw' _ ->]] /=.
by rewrite size_cat (ih _ hw') /= addn2 doubleS.
Qed.

(** Source for [elliptic_solution_order_double]: 2j = m + 1 for m odd
    and 2j = m for m even, Federer 5.2.11, p. 548. *)
Lemma elliptic_solution_order_double (m : nat) :
  (elliptic_solution_order m).*2 = if odd m then m.+1 else m.
Proof.
rewrite /elliptic_solution_order; case: ifP=> hm.
  by have := odd_double_half m.+1; rewrite /= hm.
by have := odd_double_half m; rewrite hm.
Qed.

Section SolutionLaws.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation vb := (@coordinate_basis R k).
Local Notation j := (elliptic_solution_order m).
Local Notation W := (laplacian_words m j).
Variable A : S_m H R^o 2.
Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.
Local Notation P v w :=
  (coordinate_partials NY (elliptic_kernel A (odd m) v) w).
Local Notation E := (elliptic_solution A).

Let kernel_smooth (v : Y) :
  norm_class_all_orders hN hNY punctured (elliptic_kernel A (odd m) v).
Proof. exact: federer_5_2_11_kernel_class hc (odd m) v. Qed.

Let solution_degree (s : seq 'I_m) (w : seq 'I_m) : w \in W ->
  elliptic_kernel_exponent R (odd m) - (size (s ++ w))%:R =
    2 - m%:R - (size s)%:R.
Proof.
move=> hw; rewrite size_cat (laplacian_words_size hw).
rewrite elliptic_solution_order_double /elliptic_kernel_exponent.
by case: (odd m); rewrite natrD ?natr1; lra.
Qed.

(** Source for [federer_5_2_11_solution_partials_homogeneous]: Federer
    5.2.11, p. 548: if r + m > 2, then for x <> 0 and 0 < t
      D_(i_1) ... D_(i_r) E(t x)(y) = t^(2-m-r) D_(i_1) ... D_(i_r) E(x)(y);
    r = 0 gives E(t x) = t^(2-m) E(x) for m > 2, and r = 1 gives
    D E(t x) = t^(1-m) D E(x) for m > 1. *)
Theorem federer_5_2_11_solution_partials_homogeneous (y : Y)
    (s : seq 'I_m) (x : X) (t : R) :
  (2 < m + size s)%N -> x != 0 -> 0 < t ->
  coordinate_partials NY (fun z => E z y) s (t *: x) =
    real_power t (2 - m%:R - (size s)%:R) *:
      coordinate_partials NY (fun z => E z y) s x.
Proof.
move=> hms hx ht.
have htx := kernel_positive_dilation_nonzero (inner_norm_real_norm hX) hx ht.
rewrite (elliptic_solution_partials hc y s hx)
  (elliptic_solution_partials hc y s htx).
rewrite scalerA mulrC -scalerA; congr (_ *: _).
rewrite scaler_sumr; apply: eq_bigr=> l _.
rewrite scalerA mulrC -scalerA; congr (_ *: _).
rewrite scaler_sumr big_seq_cond [RHS]big_seq_cond.
apply: eq_bigr=> w /andP [hw _].
have hd := solution_degree s hw.
have hneg : elliptic_kernel_exponent R (odd m) - (size (s ++ w))%:R < 0.
  rewrite hd; move: hms; rewrite -(ltr_nat R) natrD; lra.
have hH := coordinate_partials_positive_homogeneous (s := s ++ w)
  (kernel_smooth (vb l))
  (federer_5_2_11_kernel_homogeneous hc (odd m) (vb l)) hneg.
by rewrite (hH x t hx ht) hd.
Qed.

(** Source for [federer_5_2_11_solution_homogeneous]: Federer 5.2.11,
    p. 548: E(t x) = t^(2-m) E(x) for x <> 0, 0 < t and m > 2. *)
Theorem federer_5_2_11_solution_homogeneous (x : X) (t : R) :
  (2 < m)%N -> x != 0 -> 0 < t ->
  E (t *: x) = real_power t (2 - m%:R) *: E x.
Proof.
move=> hm hx ht; apply: hom_ext=> y; rewrite hom_scaleE.
have hm0 : (2 < m + size ([::] : seq 'I_m))%N by rewrite addn0.
have h := federer_5_2_11_solution_partials_homogeneous y hm0 hx ht.
by rewrite subr0 in h; exact: h.
Qed.

(** Source for [federer_5_2_11_solution_partials_symmetric]: Federer
    5.2.11, p. 548: for x <> 0
      D_(i_1) ... D_(i_r) E(-x)(y) = (-1)^r D_(i_1) ... D_(i_r) E(x)(y),
    since H(-x) = H(x). *)
Theorem federer_5_2_11_solution_partials_symmetric (y : Y) (s : seq 'I_m)
    (x : X) : x != 0 ->
  coordinate_partials NY (fun z => E z y) s (- x) =
    (-1) ^+ size s *: coordinate_partials NY (fun z => E z y) s x.
Proof.
move=> hx.
have hnx : - x != 0 by rewrite oppr_eq0.
rewrite (elliptic_solution_partials hc y s hx)
  (elliptic_solution_partials hc y s hnx).
rewrite scalerA mulrC -scalerA; congr (_ *: _).
rewrite scaler_sumr; apply: eq_bigr=> l _.
rewrite scalerA mulrC -scalerA; congr (_ *: _).
rewrite scaler_sumr big_seq_cond [RHS]big_seq_cond.
apply: eq_bigr=> w /andP [hw _].
have hR := coordinate_partials_reflection (s ++ w)
  (kernel_smooth (vb l))
  (fun z _ => federer_5_2_11_kernel_symmetric A (odd m) (vb l) z) hx.
rewrite hR size_cat (laplacian_words_size hw) exprD -mul2n exprM sqrrN.
by rewrite !expr1n mulr1.
Qed.

(** Source for [federer_5_2_11_solution_symmetric]: Federer 5.2.11,
    p. 548: E(-x) = E(x). *)
Theorem federer_5_2_11_solution_symmetric (x : X) : E (- x) = E x.
Proof.
have [->|hx] := eqVneq x 0; first by rewrite oppr0.
apply: hom_ext=> y.
have h := federer_5_2_11_solution_partials_symmetric y [::] hx.
by rewrite /= scale1r in h.
Qed.
End SolutionLaws.
