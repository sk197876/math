(** OpenAI (2026), Proposition 7.4. Integration as a bounded linear map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
From Federer Require Import NormBoundedBilinearUP BoundedBilinearContinuity
  ContinuousOperatorUP NormOperatorNormUP.
From Federer Require Import NormHigherCurveDerivativeUP
  NormDifferentialLocal NormDifferentialLinear NormOpenDomainLaws
  NormDifferentialConvexBound NormedPrimitiveCell NormDifferentialArithmetic
  NormDifferentialSubtraction.
From OpenAI2026aer Require Import InwardPathLinear.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerNorm MetricSubsetCorestriction ProductInnerDifferential.
From OpenAI2026aer Require Import InwardPathDerivative InwardPathTime.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathIntegral.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation gett := (fun t : T => (set_val t:R)).
Local Notation t0 := (@aer_inward_initial R).
Local Notation t1 := (@aer_inward_final R).
Local Notation coef := (@scalar_coefficient_linear_map R X).
Local Notation diff := (@has_norm_differential R R^o X abs NX setT).
Local Notation primitive := (@aer_inward_path_integral R X NX gx).
Local Notation const := (@aer_inward_path_inclusion R X NX gx).


(** Source for [aer_inward_path_integration]: blueprint ce:weights.
    Normalised primitives, when they exist for all continuous
    paths, give a bounded linear map. *)
Lemma aer_inward_path_integration :
  (forall u, exists w, primitive u w) ->
  exists H : Hom P P, norm_bounded_linear N N H /\
    forall u, primitive u (H u).
Proof.
move=> all; have [F hf] := choice all.
have lin : linear F.
  move=> a f g.
  apply: (@aer_inward_path_integral_unique R X NX gx _ _ _ (hf _)).
  split.
  - by rewrite aer_inward_path_add aer_inward_path_scale (hf f).1 (hf g).1 scaler0 add0r.
  exact (aer_inward_path_derivative_add
    (aer_inward_path_derivative_scale a (hf f).2) (hf g).2).
exists (@HomMap R P P F (introT (asboolP _) lin)); split; last exact hf.
exists 1; split; first exact: ler01.
move=> u; rewrite mul1r; exact (aer_inward_path_integral_bound (hf u)).
Qed.

Variable H : Hom P P.
Hypothesis integral : forall u, primitive u (H u).

(** Source for [aer_inward_path_constant_integral]: blueprint ce:weights.
    Integrating a constant velocity gives a straight line. *)
Lemma aer_inward_path_constant_integral x t :
  ev (H (const x)) t = gett t *: x.
Proof.
have d s : diff (coef x) (gett s) (coef (ev (const x) s)).
  exact (norm_differential_linear GA gx (norm_full_domain_interior abs _)
    (scalar_coefficient_linear_bound gx x)).
have [f [der same]] := @aer_inward_path_differentiable R X NX gx (coef x) (const x) d.
have nil : ev f t0 = 0 by rewrite same; exact (scale0r x).
rewrite (aer_inward_path_integral_unique (integral _) (conj nil der)).
exact (same t).
Qed.

(** Source for [aer_inward_path_linearity]: blueprint ce:weights.
    The primitive preserves the unit ball of continuous paths. *)
Lemma aer_inward_path_linearity u : N (H u) <= N u.
Proof. exact (aer_inward_path_integral_bound (integral u)). Qed.

End InwardPathIntegral.

Section InwardEuclideanIntegral.
Variable R : realType.

(** Source for [aer_inward_path_euclidean_integration]: blueprint ce:weights.
    Apply the construction to Euclidean space, where the
    primitive exists by integration of the coordinates. *)
Theorem aer_inward_path_euclidean_integration (m : nat) :
  let Y := R_n R m in
  let NY := inner_norm (@euclidean_inner_productP R m) in
  let gy := inner_norm_real_norm (@euclidean_inner_productP R m) in
  let Q := aer_inward_path gy in
  let M := @aer_inward_path_norm R Y NY gy in
  exists K : Hom Q Q, norm_bounded_linear M M K /\
    forall u, @aer_inward_path_integral R Y NY gy u (K u).
Proof.
move=> Y NY gy Q M.
apply: (@aer_inward_path_integration R Y NY gy)=> u.
have [F [nil df]] := @aer_inward_vector_primitive R m u.
have [f [der same]] := @aer_inward_path_differentiable R Y NY gy F u df.
exists f; split=> //.
by rewrite same.
Qed.
End InwardEuclideanIntegral.
