(** OpenAI (2026), Proposition 7.4. Differentiating continuous paths. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathDerivative.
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


(** Source for [aer_inward_path_derivative]: blueprint ce:weights.
    An extension to the line supplies the derivatives at
    both endpoints. *)
Definition aer_inward_path_derivative (f d : P) :=
  exists F : R -> X, forall t, F (gett t) = ev f t /\
    diff F (gett t) (coef (ev d t)).
Local Notation deriv := aer_inward_path_derivative.

(** Source for [aer_inward_path_integral]: blueprint ce:weights.
    A primitive on the interval is normalised at zero. *)
Definition aer_inward_path_integral (u w : P) := ev w t0 = 0 /\ deriv w u.
Local Notation primitive := aer_inward_path_integral.

(** Source for [aer_inward_path_differentiable]: blueprint ce:weights.
    A differentiable extension restricts to a continuous path. *)
Lemma aer_inward_path_differentiable (F : R -> X) (d : P) :
  (forall t, diff F (gett t) (coef (ev d t))) ->
  exists f : P, deriv f d /\ forall t, ev f t = F (gett t).
Proof.
move=> df.
have cont : continuous (fun t => (F (gett t) : real_norm_metric_space gx)).
  move=> t U nb.
  have [e ep into] := (metricType_numDomainType.nbhs_mdistP
    (F (gett t) : real_norm_metric_space gx) U).1 nb.
  have [r [rp near]] := norm_differential_continuous_at gx (df t) ep.
  apply: (metricType_numDomainType.nbhs_mdistP t _).2.
  exists r=> // s close; apply: into.
  have edge : `|gett s-gett t| < r by rewrite distrC; exact close.
  have low := near _ I edge.
  rewrite [gett t + _]addrC subrK in low.
  change (is_true (NX (F (gett t)-F (gett s)) < e)).
  by rewrite (real_seminorm_subtract gx.1).
exists (@aer_inward_path_of R X NX gx _ cont); split=> //.
by exists F=> t; split=> //; exact (df t).
Qed.

(** Source for [aer_inward_path_derivative_add]: blueprint ce:weights. *)
Lemma aer_inward_path_derivative_add f g d e :
  deriv f d -> deriv g e -> deriv (f+g) (d+e).
Proof.
move=> [F hf] [H hh]; exists (fun x => F x+H x)=> t.
rewrite !aer_inward_path_add; split; first by rewrite (hf t).1 (hh t).1.
have rule := norm_differential_add gx (hf t).2 (hh t).2.
have same : coef (ev d t+ev e t) = coef (ev d t)+coef (ev e t).
  apply: hom_ext=> x; rewrite hom_addE; exact (scalerDr x _ _).
by rewrite same.
Qed.

(** Source for [aer_inward_path_derivative_sub]: blueprint ce:weights. *)
Lemma aer_inward_path_derivative_sub f g d e :
  deriv f d -> deriv g e -> deriv (f-g) (d-e).
Proof.
move=> [F hf] [H hh]; exists (fun x => F x-H x)=> t.
rewrite !aer_inward_path_sub; split; first by rewrite (hf t).1 (hh t).1.
have rule := norm_differential_subtract GA gx (hf t).2 (hh t).2.
have same : coef (ev d t-ev e t) = coef (ev d t)-coef (ev e t).
  apply: hom_ext=> x; rewrite (linB (hom_eval_linear _)); exact (scalerBr x _ _).
by rewrite same.
Qed.

(** Source for [aer_inward_path_derivative_scale]: blueprint ce:weights. *)
Lemma aer_inward_path_derivative_scale c f d :
  deriv f d -> deriv (c *: f) (c *: d).
Proof.
move=> [F hf]; exists (fun x => c *: F x)=> t.
rewrite !aer_inward_path_scale; split; first by rewrite (hf t).1.
have rule := @norm_differential_scale R R^o X abs NX GA gx setT F _ _ c (hf t).2.
have same : coef (c *: ev d t) = c *: coef (ev d t).
  apply: hom_ext=> x; rewrite hom_scaleE.
  change (x *: (c *: ev d t) = c *: (x *: ev d t)).
  by rewrite !scalerA mulrC.
by rewrite same.
Qed.

(** Source for [aer_inward_path_integral_bound]: blueprint ce:weights.
    The primitive has uniform norm at most that of its
    derivative, since the interval has length one. *)
Lemma aer_inward_path_integral_bound u w :
  primitive u w -> N w <= N u.
Proof.
move=> [zero [F hf]].
have bound (x : R) (hx : 0 <= x <= 1) :
    exists L : Hom R^o X, diff F x L /\ forall a, NX (L a) <= N u * `|a|.
  pose t := @aer_inward_time R x hx.
  exists (coef (ev u t)); split; first exact (hf t).2.
  move=> a; change (is_true (NX (a *: ev u t) <= N u * `|a|)).
  rewrite (real_seminorm_scale gx.1) mulrC.
  exact (ler_wpM2r (normr_ge0 _) (aer_inward_path_bound u t)).
have nn := real_seminorm_nonnegative G.1 u.
apply: aer_inward_path_least=> t.
have le := @norm_differential_convex_bound R R^o X abs NX GA gx setT
  (fun s => 0 <= s <= 1) F (N u) (@scalar_closed_interval_inner_convex R 0 1)
  nn bound (gett t) (gett t0) (aer_inward_time_range t) (aer_inward_time_range t0).
have /andP[lo hi] := aer_inward_time_range t.
rewrite (hf t).1 (hf t0).1 zero !subr0 (ger0_norm lo) in le.
exact (le_trans le (ler_piMr nn hi)).
Qed.

(** Source for [aer_inward_path_integral_unique]: blueprint ce:weights.
    Two normalised primitives agree. *)
Lemma aer_inward_path_integral_unique u v w :
  primitive u v -> primitive u w -> v = w.
Proof.
move=> [v0 dv] [w0 dw].
have diff0 := aer_inward_path_derivative_sub dv dw; rewrite subrr in diff0.
have init : ev (v-w) t0 = 0 by rewrite aer_inward_path_sub v0 w0 subrr.
have le := @aer_inward_path_integral_bound 0 (v-w) (conj init diff0).
rewrite (real_seminorm_zero G.1) in le.
have small : N (v-w) = 0 by apply/eqP; rewrite eq_le le (real_seminorm_nonnegative G.1).
have nil := G.2 _ small.
by apply/eqP; rewrite -subr_eq0 nil.
Qed.
End InwardPathDerivative.
