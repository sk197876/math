(** Federer (1969), 5.2.8, pp. 542–544: the partial derivatives
    D_i K of a kernel K positively homogeneous of degree lambda are
    positively homogeneous of degree lambda-1, and they are continuous
    off the origin when K is of class infinity there. These facts are
    used in 5.2.8(5), p. 543, where D_i K has degree -m. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormClassOneUP NormRegularity
  NormedCurveDerivativeUP NormPartialDerivative EuclideanCoordinateMetric
  RealPower RealPowerSuccessor EssentialHomogeneityUP EssentialKernelHigherDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section KernelDerivativeMeanZeroHomogeneity.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation E i := (@coordinate_basis R n i).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.

(** Source for [kernel_partial_derivative_homogeneous]: Federer
    5.2.8, p. 542, with 5.2.7, p. 541. If K(t x) = t^lambda K(x) for
    x <> 0 and t > 0, then the difference quotient of K at t x with
    increment h equals t^(lambda-1) times the difference quotient of
    K at x with increment h/t. Hence D_i K(t x) = t^(lambda-1) D_i K(x). *)
Lemma kernel_partial_derivative_homogeneous (i : 'I_n) (lambda : R) (K Ki : X -> Y) :
  kernel_positively_homogeneous lambda K ->
  (forall w, w != 0 -> has_norm_partial_derivative NY K w i (Ki w)) ->
  kernel_positively_homogeneous (lambda - 1) Ki.
Proof.
move=> hHom hKi x t hx ht.
have htx : t *: x != 0 := @kernel_positive_dilation_nonzero R X N hN x t hx ht.
apply: (norm_partial_derivative_unique hNY (hKi _ htx)).
pose p := real_power t lambda.
pose c := real_power t (lambda - 1).
have hc : 0 < c := real_power_strictly_positive (lambda - 1) ht.
have hpc : p = c * t.
  have h := @real_power_add_exponents_positive R t (lambda - 1) 1 ht.
  by rewrite subrK real_power_one_exponent ?(ltW ht) in h.
move=> e he.
have hec : 0 < e / c by rewrite divr_gt0.
have [d1 [hd1 hlim]] := hKi x hx (e / c) hec.
have hNx : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
exists (t * Num.min d1 (N x)); split.
  by rewrite mulr_gt0 // lt_min hd1 hNx.
move=> h /andP [hh0 hhd].
have htN : t != 0 := lt0r_neq0 ht.
pose s := h / t.
have hsN : `|s| = `|h| / t by rewrite /s normrM normfV (gtr0_norm ht).
have hs0 : 0 < `|s| by rewrite hsN divr_gt0.
have hsd : `|s| < Num.min d1 (N x).
  by rewrite hsN ltr_pdivrMr // mulrC.
have hsd1 : `|s| < d1 by move: hsd; rewrite lt_min=> /andP [].
have hsx : `|s| < N x by move: hsd; rewrite lt_min=> /andP [].
have hxs : x + s *: E i != 0.
  apply/eqP=> h0.
  have hx' : x = - (s *: E i).
    by apply/eqP; rewrite -addr_eq0 h0.
  move: hsx; rewrite hx' inner_normN inner_normZ euclidean_coordinate_unit_norm mulr1.
  by rewrite ltxx.
have hEq : t *: x + h *: E i = t *: (x + s *: E i).
  by rewrite scalerDr scalerA /s mulrC divfK.
have hT : h^-1 *: (K (t *: x + h *: E i) - K (t *: x)) - c *: Ki x =
    c *: (s^-1 *: (K (x + s *: E i) - K x) - Ki x).
  rewrite hEq (hHom _ _ hxs ht) (hHom _ _ hx ht) -/p -scalerBr scalerA.
  rewrite [c *: (_ - Ki x)]scalerBr scalerA.
  congr (_ *: _ - _).
  rewrite /s invf_div hpc; ring.
rewrite hT (real_seminorm_scale hNY.1) (gtr0_norm hc).
have hlt := hlim s; rewrite hs0 hsd1 in hlt.
have h2 := hlt isT.
have h3 : c * NY (s^-1 *: (K (x + s *: E i) - K x) - Ki x) < c * (e / c).
  by rewrite ltr_pM2l.
by rewrite mulrCA divff ?mulr1 ?lt0r_neq0 // in h3.
Qed.

(** Source for [kernel_partial_derivative_class_zero]: Federer
    5.2.8, p. 542, with 3.1.1, p. 210. If K is of class 1 on the
    punctured space, then D_i K(w) = DK(w)(e_i) and the continuity of
    DK in the operator norm gives the continuity of D_i K. *)
Lemma kernel_partial_derivative_class_zero (i : 'I_n) (K Ki : X -> Y) :
  norm_class hN hNY punctured K 1%N ->
  (forall w, w != 0 -> has_norm_partial_derivative NY K w i (Ki w)) ->
  norm_class_zero N NY punctured Ki.
Proof.
move=> hK hKi.
have [DK hDK] := (norm_class_firstP hN hNY punctured K).1 hK.
have hDKi w : w != 0 -> DK w (E i) = Ki w.
  move=> hw; exact: (norm_partial_derivative_unique hNY
    (norm_differential_partial hN hNY (norm_class_one_differential hDK hw) i) (hKi w hw)).
move=> a ha; split; first exact: (essential_kernel_punctured_interior hN ha).
move=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [d [hd hClose]] := norm_class_one_continuity hDK ha he2.
exists d; split=> // h hah hh.
have hB := hClose h hah hh (E i).
rewrite euclidean_coordinate_unit_norm mulr1 in hB.
have hSub : (DK (a + h) - DK a) (E i) = DK (a + h) (E i) - DK a (E i).
  exact: (linB (hom_eval_linear (E i)) (DK (a + h)) (DK a)).
rewrite hSub (hDKi _ hah) (hDKi _ ha) in hB.
apply: le_lt_trans hB _.
by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
Qed.

(** Source for [kernel_partial_derivative_smooth_class_zero]: Federer
    5.2.8, p. 542, where K is of class infinity on R^m - {0}. *)
Corollary kernel_partial_derivative_smooth_class_zero (i : 'I_n) (K Ki : X -> Y) :
  norm_class_all_orders hN hNY punctured K ->
  (forall w, w != 0 -> has_norm_partial_derivative NY K w i (Ki w)) ->
  norm_class_zero N NY punctured Ki.
Proof.
move=> hK hKi; exact: (kernel_partial_derivative_class_zero (hK 1%N) hKi).
Qed.
End KernelDerivativeMeanZeroHomogeneity.
