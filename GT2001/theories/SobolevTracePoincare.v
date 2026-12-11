(** Gilbarg and Trudinger (2001), (7.44), p. 164.
    Pass the test estimate to the order-zero and first-order entries
    of the derivative family defining zero trace. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormDifferentialUP Distributions MeasureRestriction SymmetricMultiIndices
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevSpaces SobolevComponentNorm
  SobolevTraceGradientApproximation PoincareNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TracePoincare.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o _ _ GX GS U hU).
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation D1 := (@sobolev_derivatives R n 1).
Local Notation length D := (fun x : X => inner_norm hX (gt_first_order_gradient D x)).

Definition gt_zero_coordinate_multiindex : symmetric_indices n 0.
Proof.
refine (@Sub _ _ _ ([ffun _ : 'I_n => (ord0 : 'I_1)]) _).
have h : (\sum_(i < n) val ([ffun _ : 'I_n => (ord0 : 'I_1)] i))%N = 0%N.
  by apply: big1=> i _; rewrite ffunE.
by rewrite h.
Defined.

Local Notation value D := (D ord0 gt_zero_coordinate_multiindex).
Local Notation norm_family D := (sobolev_norm U p D).

Theorem gt_7_44_zero_trace_family_poincare (rho : R) (u : X -> R) (D : D1) :
  0 <= rho ->
  is_sobolev_derivative_family hU p u D ->
  (forall e : R, 0 < e -> exists (phi : DT) (Dphi : D1),
    is_sobolev_derivative_family hU p (test phi) Dphi /\
      (norm_family (fun i a x => (D i a x - Dphi i a x)%R) < e%:E)%E) ->
  (forall (phi : DT) (Dphi : D1), is_sobolev_derivative_family hU p (test phi) Dphi ->
    N (value Dphi) <= rho * N (length Dphi)) ->
  N (value D) <= rho * N (length D).
Proof.
move=> hR hD hA hTest.
have hLpD i a : L (D i a) := (hD.2 i a).2.
apply: (@gt_7_44_norm_of_test_approximation R T mu hm p rho (value D) (length D)
  hR (hLpD _ _) (@gt_first_order_gradient_length_lp R n U p hp D hLpD)).
move=> e he.
pose d : R := e/(1+n%:R).
have hDen : 0 < (1+n%:R : R) by apply: lt_le_trans (ltr01 : (0 : R) < 1) _; rewrite lerDl ler0n.
have hd : 0 < d by rewrite /d divr_gt0.
have [phi [E [hE hErr]]] := hA d hd.
have hLpE i a : L (E i a) := (hE.2 i a).2.
exists (value E), (length E); split; first exact: hLpE.
split; first exact: (@gt_first_order_gradient_length_lp R n U p hp E hLpE).
split; first exact: (hTest phi E hE).
pose F (i : 'I_2) (a : symmetric_indices n i) x := D i a x - E i a x.
have hF i a : L (F i a).
  exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ (hLpD i a) (hLpE i a)).
have hNorm := @gt_7_22_component_norm R n 1 U p hp F hF ord0 gt_zero_coordinate_multiindex.
have hSmall := le_lt_trans hNorm hErr.
have hV := @finite_total_scalar_lp_norm_exact R T mu hm p%:E _ (hF ord0 gt_zero_coordinate_multiindex).
rewrite -hV lte_fin in hSmall.
have hdE : (1+n%:R) * d = e by rewrite /d mulrCA mulfV ?mulr1 // gt_eqF.
have hdLe : d <= e.
  have hn : (0 : R) <= n%:R by rewrite ler0n.
  by nra.
split; first exact: lt_le_trans hSmall hdLe.
have hLen := @gt_7_22_gradient_length_error R n U p hp D E d hLpD hLpE (ltW hErr).
have hNeg : (fun x : T => length E x - length D x) =
    (fun x : T => -1 * (length D x - length E x)).
  by apply: funext=> x; rewrite mulN1r opprB.
have hDiff := @total_scalar_lp_subtract R T mu hm p%:E _ _
  (@gt_first_order_gradient_length_lp R n U p hp D hLpD)
  (@gt_first_order_gradient_length_lp R n U p hp E hLpE).
have hN := function_seminorm_scale (@finite_total_scalar_lp_norm_laws R T mu hm p%:E) (-1) hDiff.
rewrite normrN normr1 mul1r in hN.
rewrite hNeg hN; apply: le_lt_trans hLen _.
by rewrite -hdE ltr_pM2r // ltrDr.
Qed.
End TracePoincare.
