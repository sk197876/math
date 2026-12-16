(** OpenAI (2026), Proposition 7.4. Shortening the time interval. *)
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
From OpenAI2026aer Require Import InwardPathIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathDilation.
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
Variable s : T.


(** Source for [aer_inward_time_product_range]: blueprint ce:weights. *)
Lemma aer_inward_time_product_range (t : T) :
  @aer_inward_unit_interval R (gett t*gett s).
Proof.
have /andP[a b] := aer_inward_time_range t.
have /andP[c d] := aer_inward_time_range s.
rewrite /aer_inward_unit_interval /= in_itv.
change (is_true (0 <= gett t*gett s <= 1)).
by rewrite (mulr_ge0 a c) (le_trans (ler_piMr a d) b).
Qed.

(** Source for [aer_inward_time_product]: blueprint ce:weights.
    Run the original curve up to time s. *)
Definition aer_inward_time_product : T -> T :=
  @metric_subset_corestriction R line T (@aer_inward_unit_interval R)
    (fun t => gett t*gett s) aer_inward_time_product_range.
Local Notation mul := aer_inward_time_product.

(** Source for [aer_inward_time_product_continuous]: blueprint ce:weights. *)
Lemma aer_inward_time_product_continuous : continuous mul.
Proof.
apply: metric_subset_corestriction_continuous=> t.
exact (@continuousM R T (fun x => gett x) (fun _ => gett s) t
  (@metric_subset_inclusion_continuous R line (@aer_inward_unit_interval R) t)
  (@cst_continuous T line (gett s) t)).
Qed.

(** Source for [aer_inward_time_product_zero]: blueprint ce:weights. *)
Lemma aer_inward_time_product_zero : mul t0 = t0.
Proof. apply: val_inj; change ((0:R)*gett s = 0); exact: mul0r. Qed.

(** Source for [aer_inward_time_product_one]: blueprint ce:weights. *)
Lemma aer_inward_time_product_one : mul t1 = s.
Proof. apply: val_inj; change ((1:R)*gett s = gett s); exact: mul1r. Qed.

(** Source for [aer_inward_path_dilate]: blueprint ce:weights. *)
Definition aer_inward_path_dilate (u : P) :=
  @aer_inward_path_of R X NX gx (fun t => ev u (mul t))
    (fun t => continuous_comp (@aer_inward_time_product_continuous t)
      (@aer_inward_path_continuous R X NX gx u (mul t))).
Local Notation dil := aer_inward_path_dilate.

(** Source for [aer_inward_path_dilateE]: blueprint ce:weights. *)
Lemma aer_inward_path_dilateE u t : ev (dil u) t = ev u (mul t).
Proof. by []. Qed.

(** Source for [aer_inward_path_dilate_bound]: blueprint ce:weights.
    Scaling the velocity and restricting the time interval
    both preserve the uniform bound. *)
Lemma aer_inward_path_dilate_bound u : N (gett s *: dil u) <= N u.
Proof.
have /andP[lo hi] := aer_inward_time_range s.
rewrite (real_seminorm_scale G.1) (ger0_norm lo).
apply: (le_trans (ler_piMl (real_seminorm_nonnegative G.1 _) hi)).
by apply: aer_inward_path_least=> t; rewrite aer_inward_path_dilateE; exact: aer_inward_path_bound.
Qed.

Variable H : Hom P P.
Hypothesis integral : forall u, primitive u (H u).

(** Source for [aer_inward_path_dilate_integral]: blueprint ce:weights.
    Under the change of parameter the velocity acquires a
    factor s, whereas the position is only composed with the
    change of parameter. *)
Theorem aer_inward_path_dilate_integral u :
  H (gett s *: dil u) = dil (H u).
Proof.
have [zero [F hf]] := integral u.
apply: (aer_inward_path_integral_unique (integral _)).
split; first by rewrite aer_inward_path_dilateE aer_inward_time_product_zero.
pose L := @scalar_coefficient_linear_map R R^o (gett s).
exists (fun r => F (L r))=> t.
rewrite aer_inward_path_dilateE aer_inward_path_scale aer_inward_path_dilateE.
split; first exact (hf (mul t)).1.
have d := norm_differential_linear GA GA (norm_full_domain_interior abs (gett t))
  (scalar_coefficient_linear_bound GA (gett s)).
have chain := @norm_differential_compose_on R R^o R^o X abs abs NX GA GA gx
  setT setT L F (gett t) L (coef (ev u (mul t))) (fun _ _ => I) d (hf (mul t)).2.
have same : hom_comp (coef (ev u (mul t))) L = coef (gett s *: ev u (mul t)).
  apply: hom_ext=> r; rewrite hom_compE.
  change ((r*gett s) *: ev u (mul t) = r *: (gett s *: ev u (mul t))).
  by rewrite scalerA.
by rewrite -same.
Qed.
End InwardPathDilation.
