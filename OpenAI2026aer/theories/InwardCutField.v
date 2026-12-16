(** OpenAI (2026), Lemma 8.1. The local test at an arbitrary point of the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.
From Federer Require Import NormClassOneActualField DifferentialGradientUP
  NormClassOneRestriction TensorUP.
From OpenAI2026aer Require Import HeightCalculus RadiusSquare.
From Federer Require Import MetricSubsetBackground FiniteCoordinates
  HomInner HomInnerCoordinates.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import MeanHeightCalculus HeightProduct HeightDerivative
  NormalTrace NearestTube.

From Federer Require Import NormDifferentialLocal NormDifferentialChain NormRegularityLocal.
From OpenAI2026aer Require Import MeanCutoff InwardCutoffProfile ShapeBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCutField.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation HomR := (Hom E R^o).
Variable U : set X.
Variable S : set X.
Variable k : R.
Local Notation G := (projection_grassmann R n m).
Local Notation P T := (set_val (T : G) : Hom E E).
Local Notation basis := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => x-p x).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable a : X.
Variables (f df : R -> R) (M H : R).
Hypotheses (profile : aer_inward_profile f df M) (hp : 0 < H).
Local Notation cut := (aer_inward_profile_cut profile).
Local Notation d := (fun x : X => N (p x-a)).
Local Notation A := ((H^+2)^-1).
Local Notation t := (fun x : X => A*d x^+2+1).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).


(** Source for [aer_inward_cut]: blueprint eq:in:localdensity.
    Compose the radial cut-off on the ambient space with the
    nearest point projection. *)
Definition aer_inward_cut (x : X) := f (t x).

Local Notation w := aer_inward_cut.

(** Source for [aer_inward_cut_values]: blueprint eq:in:localdensity. *)
Lemma aer_inward_cut_values x :
  [ /\ 0 <= w x <= 1, d x <= H -> w x = 1 &
    2*H <= d x -> w x = 0 /\ df (t x) = 0 ].
Proof.
have pos := exprn_gt0 2 hp.
have ap : 0 < A by rewrite invr_gt0.
split; first exact (aer_mean_range cut _).
- move=> near; apply: (aer_mean_inner cut).
  have le := ler_wpM2l (ltW ap) (lerXn2r 2 (inner_norm_nonnegative hB _) (ltW hp) near).
  by rewrite mulVf ?gt_eqF // in le; lra.
move=> far; apply: (aer_mean_outer cut).
have two := mulr_gt0 (ltr0n R 2) hp.
have le := ler_wpM2l (ltW ap) (lerXn2r 2 (ltW two) (inner_norm_nonnegative hB _) far).
by rewrite exprMn mulrCA mulVf ?gt_eqF // mulr1 expr2 in le; lra.
Qed.

Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U p F.

(** Source for [aer_inward_cut_inner_field]: blueprint eq:in:localdensity.
    Use the squared distance, including at the centre. *)
Lemma aer_inward_cut_inner_field :
  exists D : E -> HomR, is_norm_class_one_field N abs U w D /\
    forall x v, U x ->
      D x v = A*(2*B (p x-a) (F x v))*df (t x).
Proof.
have it x (_ : @setT X x) : norm_domain_interior N setT x by exists 1; split=> //.
have dv := aer_radial_vector_field a it.
have [Q [dq v2]] := aer_square_field dv.
have [L [dl scale]] := aer_scalar_field_factor A dq.
have d1 := aer_shift_field 1 dl.
pose h (y : E) := A*(N (y-a))^+2+1.
have ch := (@norm_class_firstP R E R^o N abs GN GA setT h).2 (ex_intro _ _ d1).
have cp := (@norm_class_firstP R E E N N GN GN U p).2 (ex_intro _ _ dp).
have ct := @norm_class_compose_on R E E R^o N N abs GN GN GA U setT p h 1
  (fun _ _ => I) cp ch.
have sf := aer_mean_profile cut.
have cw := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA U setT t f 1
  (fun _ _ => I) ct (sf.1 1%N).
have [D field] := (@norm_class_firstP R E R^o N abs GN GA U w).1 cw.
exists D; split=> // x v ux.
have ds := @norm_differential_compose_on R E E R^o N N abs GN GN GA U setT p h x _ _
  (fun _ _ => I) (norm_class_one_differential dp ux) (norm_class_one_differential d1 I).
have dw := @norm_differential_compose_on R E R^o R^o N abs abs GN GA GA U setT t f x _ _
  (fun _ _ => I) ds (sf.2 _).
by rewrite (norm_differential_unique GN GA (norm_class_one_differential field ux) dw)
  !hom_compE (scale _ _ I) (v2 _ _ I) hom_of_linearE.
Qed.

(** Source for [aer_inward_cut_field]: blueprint eq:in:localdensity.
    One factor of the cut-off remains in the derivative of
    its square. Keep this factor in the mixed term. *)
Theorem aer_inward_cut_field :
  exists D : E -> HomR,
    is_norm_class_one_field N abs U (fun x => w x^+2) D /\
    forall x v, U x ->
      `|D x v|*H <= 16*M*w x*N v /\ (2*H <= d x -> D x v = 0).
Proof.
have [D [field value]] := aer_inward_cut_inner_field.
have [G0 [reg rule]] := aer_scalar_field_product field field.
exists G0; split; first by rewrite (funext (fun x => expr2 (w x))).
move=> x v ux.
have [/andP[wn _] _ off] := aer_inward_cut_values x.
rewrite (rule _ _ ux).
split; last by move=> far; rewrite (off far).1 mulr0 mul0r addr0.
have nn := inner_norm_nonnegative hB v.
have mn := le_trans ler01 (aer_inward_profile_constant profile).
case: (leP (2*H) (d x))=> far.
- by rewrite (off far).1 mulr0 mul0r addr0 normr0 mul0r !mulr0 mul0r.
have pos := exprn_gt0 2 hp.
have ap : 0 < A by rewrite invr_gt0.
have two : 0 <= (2:R) by lra.
have step := le_trans (inner_cauchy hB _ _)
  (ler_pM (inner_norm_nonnegative hB _) (inner_norm_nonnegative hB _)
    (ltW far) (aer_nearest_lengths tube dp v ux).1).
have small : `|D x v|*H <= 8*M*N v.
  rewrite (value _ _ ux) !normrM (gtr0_norm ap) (ger0_norm two).
  have le := ler_pM (mulr_ge0 (ltW ap) (mulr_ge0 two (normr_ge0 _))) (normr_ge0 _)
    (ler_wpM2l (ltW ap) (ler_wpM2l two step)) (aer_inward_profile_bound profile (t x)).
  apply: (le_trans (ler_wpM2r (ltW hp) le)).
  have eqn : A*(2*(2*H*(2*N v)))*M*H = 8*M*N v*(A*H^+2) by ring.
  by rewrite eqn mulVf ?gt_eqF // mulr1.
apply: (le_trans (ler_wpM2r (ltW hp) (ler_normD _ _))).
rewrite !normrM (ger0_norm wn).
have le := ler_wpM2l wn small.
have eqn : (`|D x v|*w x+w x* `|D x v|)*H = 2*(w x*(`|D x v|*H)) by ring.
by rewrite eqn; lra.
Qed.
End InwardCutField.
