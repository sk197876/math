(** Gilbarg and Trudinger (2001), (7.16) and (7.22), pp. 149 and 153.
    Integrate the classical derivative by parts against each smooth
    compact test to identify it with the weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP
  NormDifferentialLocal NormOpenDomainLaws NormBoundedLinearTopology NormClassOneUP NormRegularity
  NormRegularityLocal NormRegularityOperations NormClassOneDirectionalField Hom FiniteCoordinates
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport Distributions
  RealSubsetIntegralGraph SummableRealFunctionUP RegularityByParts
  SymmetricMonomialTuples DistributionIteratedDerivative.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevFirstOrderTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ClassicalDerivative.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS
  U hU E ev hE D hD).

Theorem gt_7_22_smooth_test_whole_extension (theta : DT) :
  exists (C : smooth_compact_set GX setT) (L : X -> Hom X R^o),
    smooth_compact_carrier C `<=` U /\
    (forall x, ~ smooth_compact_carrier C x -> tv theta x = 0) /\
    is_norm_class_one_field NX NS setT (tv theta) L.
Proof.
have [K hK] := @smooth_test_support_bound R X R^o NX NS GX GS U E ev hE theta.
pose C := smooth_compact_carrier K.
have hC := smooth_compact_is_compact K.
have hCU x : C x -> U x := @smooth_compact_in_domain R X NX GX U K x.
have hOff : forall x, ~ C x -> tv theta x = 0.
  exact: (@smooth_function_compact_support_iff R X R^o NX NS GX GS U E ev hE K
    (smooth_test_inclusion hE theta)).1 hK.
have hClass := @smooth_test_value_smooth R X R^o NX NS GX GS U E ev hE theta.
have hFull : norm_class GX GS setT (tv theta) 1%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (U x))=> hx.
  - exists U,(tv theta); by repeat split=> //; exact: hClass.
  have hClosed : @closed XT C := compact_closed (@metric_hausdorff R XT) hC.
  have hInterior y (hy : ~ C y) : norm_domain_interior NX (~` C) y.
    apply: (norm_domain_interior_neighbourhood GX (~` C) y).2.
    exact: open_nbhs_nbhs (conj (closed_openC hClosed) hy).
  exists (~` C),(fun _ => 0); split.
  - by move=> hxK; exact: hx (hCU x hxK).
  split; first by [].
  split; first exact: norm_class_constant hInterior.
  by move=> y hy; rewrite hOff.
have [L hL] := (@norm_class_firstP R X R^o NX NS GX GS setT (tv theta)).1 hFull.
pose C0 := @Build_smooth_compact_set R X NX GX setT C (fun _ _ => Logic.I) hC.
by exists C0,L; split=> //; split.
Qed.

Theorem gt_7_22_classical_first_weak_derivative_on (u : X -> R^o) (P : X -> Hom X R^o)
    (i : 'I_n) (v : X -> R^o) :
  is_norm_class_one_field NX NS U u P ->
  @locally_integrable R n U u -> @locally_integrable R n U v ->
  (forall x, U x -> v x = P x (ex i)) ->
  @has_weak_derivative R n U hU 1%N (gt_one_coordinate_multiindex i) u v.
Proof.
move=> hP hu hv hAgree; split=> // theta.
have [C0 [L [hCU [hOff hL]]]] := gt_7_22_smooth_test_whole_extension theta.
pose C := smooth_compact_carrier C0.
have hC := smooth_compact_is_compact C0.
have hCT : @compact T C.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hC.
  change (@compact T ((fun x : X => x) @` C)) in h.
  by rewrite image_id in h.
have [b [hb hBP]] := @regularity_by_parts R n U C hU hCT hCU u (tv theta) P L i hP hL hOff.
have hLD x : has_norm_differential NX NS setT (tv theta) x (L x).
  exact: (@norm_class_one_differential R X R^o NX NS setT _ _ hL x Logic.I).
have hL0 x : ~ C x -> L x = 0 :=
  @norm_differential_zero_off_compact R X R^o NX NS GX GS C0 _ L hOff hLD x.
exists b; split.
- apply: (@real_subset_integral_total R T Leb U _ _ b%:E _ _).2 hb.
  + move=> x hx.
    have hLU := @norm_differential_restrict R X R^o NX NS setT U
      (tv theta) x (L x) (fun _ _ => Logic.I) (@hU x hx) (hLD x).
    by rewrite (@gt_7_22_first_test_derivative R n U hU theta i x (L x) hx hLU).
  move=> x hx.
  have hCx : ~ C x by move=> h; exact: hx (hCU x h).
  by rewrite hL0 // hom_zeroE mulr0.
rewrite expr1 mulN1r.
apply: (@real_subset_integral_total R T Leb U _ _ (-b)%:E _ _).2 hBP.
- by move=> x hx; rewrite hAgree.
move=> x hx.
have hCx : ~ C x by move=> h; exact: hx (hCU x h).
by rewrite hOff // mulr0.
Qed.
Theorem gt_7_22_classical_first_weak_derivative (u : X -> R^o) (P : X -> Hom X R^o)
    (i : 'I_n) :
  is_norm_class_one_field NX NS U u P ->
  @locally_integrable R n U u -> @locally_integrable R n U (fun x => P x (ex i)) ->
  @has_weak_derivative R n U hU 1%N (gt_one_coordinate_multiindex i) u (fun x => P x (ex i)).
Proof.
move=> hP hu hv.
exact: (@gt_7_22_classical_first_weak_derivative_on u P i (fun x => P x (ex i)) hP hu hv (fun _ _ => erefl _)).
Qed.
End ClassicalDerivative.
