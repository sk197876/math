(** OpenAI (2026), Proposition 7.4. The endpoint as a function of the initial velocity *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import TensorUP ModuleQuotient SubspaceCarrier RealNormUP NormMetric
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
From OpenAI2026aer Require Import InwardPathIntegral.
From Federer Require Import NormDiffeomorphismUP NormRegularity NormRegularityOperations.
From OpenAI2026aer Require Import InwardBanachInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathEndpoint.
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

Variables (A : set P) (j : nat) (H : Hom P P) (g : P -> P).
Local Notation Id := (hom_of_linear (linear_id P)).
Local Notation idX := (hom_of_linear (linear_id X)).
Local Notation vel v := (g (const v)).
Local Notation pos v := (H (vel v)).
Local Notation E := (fun v => ev (pos v) t1).
Local Notation ball r := [set v | NX v < r].
Local Notation D := [set v | setT v /\ A (const v)].
Local Notation L := (hom_comp (@aer_inward_path_eval R X NX gx t1) H).
Hypotheses (bh : norm_bounded_linear N N H) (integral : forall u, primitive u (H u))
  (jp : (0 < j)%N) (origin : A 0) (cg : norm_class G G A g j) (zero : g 0 = 0)
  (dg : has_norm_differential N N A g 0 Id).


(** Source for [aer_inward_endpoint_map]: blueprint ce:weights.
    Linearising at the constant zero path reduces the endpoint
    map to integration of a constant velocity. *)
Lemma aer_inward_endpoint_map :
  [ /\ norm_class gx gx D E j, E 0 = 0 & has_norm_differential NX NX D E 0 idX ].
Proof.
have bc := @aer_inward_path_inclusion_bound R X NX gx.
have bl := norm_bounded_linear_compose bh (@aer_inward_path_eval_bound R X NX gx t1).
have cc := @norm_class_linear R X P NX N gx G setT const j
  (fun x _ => norm_full_domain_interior NX x) bc.
have cl := @norm_class_linear R P X N NX G gx setT L j
  (fun u _ => norm_full_domain_interior N u) bl.
have cv : norm_class gx G D (fun v => vel v) j := norm_class_composition cc cg.
have nil : const 0 = 0 := lin0 (hom_linear const).
have at0 : D 0 by split=> //; rewrite nil.
split.
- exact (@norm_class_compose_on R X P X NX N NX gx G gx D setT
    (fun v => vel v) L j (fun _ _ => I) cv cl).
- by rewrite nil zero (lin0 (hom_linear H)) aer_inward_path_zero.
have oc := (@norm_class_continuous R X P NX N gx G D _ j cv 0 at0).1.
have dc := @norm_differential_linear R X P NX N gx G D 0 const oc bc.
have dl := @norm_differential_linear R P X N NX G gx setT (vel 0) L
  (norm_full_domain_interior N _) bl.
have dm : has_norm_differential N N A g (const 0) Id by rewrite nil.
have dv := @norm_differential_compose_on R X P P NX N N gx G G D A const g 0 _ _
  (fun x ax => ax.2) dc dm.
have de := @norm_differential_compose_on R X P X NX N NX gx G gx D setT
  (fun v => vel v) L 0 _ _ (fun _ _ => I) dv dl.
have same : hom_comp L (hom_comp Id const) = idX.
  apply: hom_ext=> v.
  change (ev (H (const v)) t1 = v).
  rewrite (@aer_inward_path_constant_integral R X NX gx H integral v t1).
  exact (scale1r v).
by rewrite same in de.
Qed.

(** Source for [aer_inward_endpoint_inverse]: blueprint ce:weights.
    The initial velocity serves as a coordinate on a neighbourhood
    of the initial point. *)
Theorem aer_inward_endpoint_inverse :
  is_complete_metric_space (real_norm_metric_space gx) ->
  exists (r : R) J, [ /\ 0 < r, (forall v, ball r v -> A (const v)),
    J 0 = 0, is_norm_diffeomorphism gx gx (ball r) (E @` ball r) E J j &
    has_norm_differential NX NX (E @` ball r) J 0 idX ].
Proof.
move=> full.
have [ce e0 de] := aer_inward_endpoint_map.
have at0 : D 0 by split=> //; rewrite (lin0 (hom_linear const)).
have [r [J [rp sub j0 inv dj]]] :=
  @aer_inward_banach_inverse R X NX gx full D E j jp ce at0 e0 de.
exists r,J; split=> // v small.
exact (sub _ small).2.
Qed.
End InwardPathEndpoint.
