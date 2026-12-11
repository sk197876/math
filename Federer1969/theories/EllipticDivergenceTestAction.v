(** Federer (1969), 5.2.3, p. 537: the weak divergence
    equation uses the distributional derivatives of the flux
    in the sense of 4.1.1, p. 346. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom CoefficientCoordinates GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP RealMetricBackground NormDifferentialUP Distributions
  MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP RealSubsetIntegralGraph SummableRealArithmetic LatticeL1ApproximationLaws
  EllipticDistributionLimitUP EllipticFiniteTestIntegrals EllipticScalarDistributionUnique.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DivergenceTestAction.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation S := [set x : T | U x].
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation ex := (@coordinate_basis R m).
Local Notation DP i := (@distribution_test_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD (ex i)).
Local Notation Der i := (@distribution_directional_derivative R X R^o NX NS GX GS U hU E ev hE D hD (ex i)).
Local Notation int := (fun (g : T -> R) a => is_measure_subset_integral mu S (real_total_integrand g) a%:E).
Variables (P : 'I_m -> 'I_k -> DD) (Q : 'I_k -> DD).
Variables (p : 'I_m -> 'I_k -> X -> R^o) (q : 'I_k -> X -> R^o).
Local Notation hDensity := (@is_elliptic_scalar_distribution_density R m U hU).

(** Source for [elliptic_divergence_action_integral]: the negative
    distributional divergence of the coordinate flux plus the
    zero-order distribution acts by the integral against the
    printed test and gradient of the test in Federer 5.2.3, p. 537. *)
Theorem elliptic_divergence_action_integral (psi : 'I_k -> DT) :
  (forall i j, hDensity (P i j) (p i j)) ->
  (forall j, hDensity (Q j) (q j)) ->
  int (fun x => \sum_(j < k) ((\sum_(i < m) p i j x * tv (DP i (psi j)) x) + q j x * tv (psi j) x))
    (\sum_(j < k) (- (\sum_(i < m) dv (Der i (P i j)) (psi j)) + dv (Q j) (psi j))).
Proof.
move=> hP hQ.
pose hm := euclidean_lebesgue_is_measure R m.
apply: (@elliptic_finite_test_subset_integrals_sum R T mu hm S [the finType of 'I_k]).
move=> j.
have hDsum : int (fun x => \sum_(i < m) p i j x * tv (DP i (psi j)) x)
    (- (\sum_(i < m) dv (Der i (P i j)) (psi j))).
  rewrite -sumrN; apply: (@elliptic_finite_test_subset_integrals_sum R T mu hm S [the finType of 'I_m]).
  move=> i.
  have hEval := @distribution_directional_derivative_evaluation R X R^o NX NS GX GS
    U hU E ev hE D hD (ex i) (P i j) (psi j).
  rewrite hEval opprK.
  exact (hP i j (DP i (psi j))).
pose g (x : T) := \sum_(i < m) p i j x * tv (DP i (psi j)) x.
pose w (x : T) := q j x * tv (psi j) x.
pose a := - (\sum_(i < m) dv (Der i (P i j)) (psi j)).
pose b := dv (Q j) (psi j).
have hCut (z : T -> R) (c : R) := @real_subset_integral_total R T mu S z
    (fun x=> if pselect (S x) then z x else 0) c%:E.
have hOn (z : T -> R) x : S x -> (if pselect (S x) then z x else 0) = z x.
  by case: pselect.
have hOff (z : T -> R) x : ~ S x -> (if pselect (S x) then z x else 0) = 0.
  by case: pselect.
have hg := (hCut g a (hOn g) (hOff g)).1 hDsum.
have hw := (hCut w b (hOn w) (hOff w)).1 (hQ j (psi j)).
have hSum := real_total_integral_add hm hg hw.
apply: (@real_subset_integral_total R T mu S (fun x=>g x+w x) _ (a+b)%:E _ _).2 hSum.
- by move=> x hx; rewrite !hOn.
- by move=> x hx; rewrite !hOff // add0r.
Qed.

(** Source for [elliptic_divergence_each_coordinate_iff]: the last
    display of Federer 5.2.3, p. 537, asserts one distributional
    equation for each component. A vector test with a single
    scalar component extracts its equation. *)
Theorem elliptic_divergence_each_coordinate_iff :
  (forall psi : 'I_k -> DT,
    \sum_(j < k) (- (\sum_(i < m) dv (Der i (P i j)) (psi j)) + dv (Q j) (psi j)) = 0) <->
  (forall j (phi : DT), - (\sum_(i < m) dv (Der i (P i j)) phi) + dv (Q j) phi = 0).
Proof.
split.
- move=> h j phi.
  pose psi l : DT := if l == j then phi else 0.
  have hZero (L : DD) : dv L 0=0 by rewrite -(hom_as_linearE (dv L)) linear0.
  have hOff l : l != j ->
      - (\sum_(i < m) dv (Der i (P i l)) (psi l)) + dv (Q l) (psi l)=0.
    move=> hl.
    have hArg : psi l=0 by rewrite /psi (negbTE hl).
    have hSum0 : (\sum_(i < m) dv (Der i (P i l)) (psi l)) = 0.
      apply: big1=> i _.
      exact (eq_trans (congr1 (dv (Der i (P i l))) hArg) (hZero (Der i (P i l)))).
    have hQ0 := eq_trans (congr1 (dv (Q l)) hArg) (hZero (Q l)).
    by rewrite hSum0 hQ0 oppr0 addr0.
  pose action (l : 'I_k) :=
    - (\sum_(i < m) dv (Der i (P i l)) (psi l)) + dv (Q l) (psi l).
  have hRest : (\sum_(l < k | l != j) action l)=0.
    by apply: big1=> l hl; exact: hOff l hl.
  have hT := h psi.
  change ((\sum_(l < k) action l)=0) in hT.
  rewrite (bigD1 j) //= hRest addr0 in hT.
  have hPsi : psi j=phi by rewrite /psi eqxx.
  by rewrite /action hPsi in hT.
- move=> h psi; by apply: big1=> j _; exact: h.
Qed.

(** Source for [elliptic_divergence_continuous_residual_iff]: the
    pointwise reading of the last display in Federer 5.2.3, p. 537,
    when the derivatives there give a continuous residual. The
    distributional reading above also applies to the rough data
    in the preceding paragraphs. *)
Theorem elliptic_divergence_continuous_residual_iff (g : 'I_k -> T -> real_line_metric R) :
  (forall j (x : T), U x -> g j @ nbhs x --> g j x) ->
  (forall j, hDensity (- (\sum_(i < m) Der i (P i j)) + Q j) (g j)) ->
  ((forall psi : 'I_k -> DT,
    \sum_(j < k) (- (\sum_(i < m) dv (Der i (P i j)) (psi j)) + dv (Q j) (psi j)) = 0)
   <-> forall j x, U x -> g j x=0).
Proof.
move=> hC hG.
have hPlus (L M : DD) : dv (L+M) = dv L+dv M.
  by rewrite -(hom_as_linearE dv) linearD !hom_as_linearE.
have hNeg (L : DD) : dv (-L) = - dv L.
  by rewrite -(hom_as_linearE dv) linearN !hom_as_linearE.
have hSum j : dv (\sum_(i < m) Der i (P i j)) = \sum_(i < m) dv (Der i (P i j)).
  rewrite -(hom_as_linearE dv) linear_sum.
  by apply: eq_bigr=> i _; rewrite hom_as_linearE.
have hAct j (psi : DT) : dv (- (\sum_(i < m) Der i (P i j)) + Q j) psi =
    - (\sum_(i < m) dv (Der i (P i j)) psi) + dv (Q j) psi.
  rewrite hPlus hNeg hSum hom_addE.
  pose F (i : 'I_m) := dv (Der i (P i j)).
  have hEval := @hom_sum_coefficientsE R DT R^o [the finType of 'I_m] F psi.
  exact (congr1 (fun a : R=>-a + dv (Q j) psi) hEval).
have hZero (w : T -> R) (hw : forall x, S x -> w x=0) : int w 0.
  apply: (@real_subset_integral_total R T mu S w (fun _=>0) 0%E
    (fun x hx=>esym (hw x hx)) (fun _ _=>erefl _)).2.
  exact: real_total_zero_integral (euclidean_lebesgue_is_measure R m).
rewrite elliptic_divergence_each_coordinate_iff.
split.
- move=> h j.
  apply: (@elliptic_continuous_scalar_test_values_unique R m U hU (g j) (fun _=>0) (hC j)).
  + move=> x _; exact: cvg_cst.
  move=> psi; exists 0; split.
  + have hInt := hG j psi; by rewrite hAct (h j psi) in hInt.
  apply: hZero=> x _; by rewrite mul0r.
move=> h j psi.
have hI := hG j psi.
have hJ : int (fun x=>g j x * tv psi x) 0.
  apply: hZero=> x hx; by rewrite (h j x hx) mul0r.
have he := EFin_inj (measure_integral_unique hI hJ).
by rewrite hAct in he.
Qed.
End DivergenceTestAction.
