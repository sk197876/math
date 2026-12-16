(** OpenAI (2026), Proposition 7.4. Continuous paths on the unit interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPath.
Variable R : realType.
Local Notation line := (real_line_metric R).


(** Source for [aer_inward_unit_interval]: blueprint ce:weights.
    The exponential map will be defined by the position of a
    geodesic at time one. *)
Definition aer_inward_unit_interval : set line := `[(0:R),1].
Local Notation T := (metric_subset aer_inward_unit_interval).

(** Source for [aer_inward_time]: blueprint ce:weights. *)
Definition aer_inward_time (t : R) (ht : 0 <= t <= 1) : T :=
  Sub t (mem_set (ltac:(by rewrite /aer_inward_unit_interval /= in_itv) :
    aer_inward_unit_interval t)).

(** Source for [aer_inward_initial]: blueprint ce:weights. *)
Definition aer_inward_initial := @aer_inward_time 0 (andb_true_intro (conj (lexx _) ler01)).

(** Source for [aer_inward_final]: blueprint ce:weights. *)
Definition aer_inward_final := @aer_inward_time 1 (andb_true_intro (conj ler01 (lexx _))).

(** Source for [aer_inward_time_range]: blueprint ce:weights. *)
Lemma aer_inward_time_range (t : T) : 0 <= (set_val t:R) <= 1.
Proof. by have := set_valP t; rewrite /aer_inward_unit_interval /= in_itv. Qed.

(** Source for [aer_inward_time_compact]: blueprint ce:weights. *)
Lemma aer_inward_time_compact : compact (@setT T).
Proof.
apply: compact_metric_subset_whole; exact: segment_compact.
Qed.

Variables (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation Y := (real_norm_metric_space gx).
Local Notation F := (GRing.Lmodule.clone R (T -> X) _).

(** Source for [aer_inward_path_subspace]: blueprint ce:weights.
    Addition and scalar multiplication preserve continuity. *)
Definition aer_inward_path_subspace : subspace F.
Proof.
refine (@Subspace R F (fun f => continuous (f : T -> Y)) _ _ _).
- exact (@cst_continuous T Y (0:X)).
- move=> f g cf cg t.
  exact (continuous_comp (@topological_pair_continuous T Y Y f g cf cg t)
    (@real_norm_metric_add_continuous R X NX gx (f t,g t))).
move=> c f cf t.
exact (continuous_comp (cf t) (@real_norm_metric_scale_continuous R X NX gx c (f t))).
Defined.

(** Source for [aer_inward_path]: blueprint ce:weights.
    The operations on continuous paths are pointwise. *)
Definition aer_inward_path : lmodType R :=
  [the lmodType R of subspace_space aer_inward_path_subspace].
Local Notation P := aer_inward_path.

(** Source for [aer_inward_path_at]: blueprint ce:weights. *)
Definition aer_inward_path_at (f : P) (t : T) := subspace_val f t.
Local Notation ev := aer_inward_path_at.

(** Source for [aer_inward_path_continuous]: blueprint ce:weights. *)
Lemma aer_inward_path_continuous (f : P) : continuous (ev f : T -> Y).
Proof. exact (subspace_valP f). Qed.

(** Source for [aer_inward_path_of]: blueprint ce:weights. *)
Definition aer_inward_path_of (f : T -> Y) (cf : continuous f) : P :=
  @subspace_lift R F aer_inward_path_subspace f cf.

(** Source for [aer_inward_path_ofE]: blueprint ce:weights. *)
Lemma aer_inward_path_ofE f cf t : ev (@aer_inward_path_of f cf) t = f t.
Proof. by []. Qed.

(** Source for [aer_inward_path_ext]: blueprint ce:weights. *)
Lemma aer_inward_path_ext (f g : P) :
  (forall t, ev f t = ev g t) -> f = g.
Proof. move=> same; apply: subspace_val_injective; exact: funext same. Qed.

(** Source for [aer_inward_path_linear]: blueprint ce:weights. *)
Lemma aer_inward_path_linear (t : T) : linear (fun f : P => ev f t).
Proof.
move=> c f g; exact (congr1 (fun h : F => h t)
  (@subspace_val_linear R F aer_inward_path_subspace c f g)).
Qed.

(** Source for [aer_inward_path_zero]: blueprint ce:weights. *)
Lemma aer_inward_path_zero t : ev 0 t = 0.
Proof. exact (lin0 (aer_inward_path_linear t)). Qed.

(** Source for [aer_inward_path_add]: blueprint ce:weights. *)
Lemma aer_inward_path_add f g t : ev (f+g) t = ev f t + ev g t.
Proof. exact (linD (aer_inward_path_linear t) f g). Qed.

(** Source for [aer_inward_path_sub]: blueprint ce:weights. *)
Lemma aer_inward_path_sub f g t : ev (f-g) t = ev f t - ev g t.
Proof. exact (linB (aer_inward_path_linear t) f g). Qed.

(** Source for [aer_inward_path_scale]: blueprint ce:weights. *)
Lemma aer_inward_path_scale c f t : ev (c *: f) t = c *: ev f t.
Proof. exact (linZ (aer_inward_path_linear t) c f). Qed.

(** Source for [aer_inward_path_norm]: blueprint ce:weights.
    Use the uniform norm of Federer (1969), 2.5.19, p. 113,
    on the continuous scalar function given by the pointwise norm. *)
Definition aer_inward_path_norm (f : P) :=
  @compact_support_uniform_norm R T (fun t => NX (ev f t)).
Local Notation N := aer_inward_path_norm.

(** Source for [aer_inward_path_norm_laws]: blueprint ce:weights. *)
Lemma aer_inward_path_norm_laws f :
  is_uniform_function_norm (fun t => NX (ev f t)) (N f).
Proof.
apply: compact_support_uniform_norm_specification; split.
- move=> t; exact (continuous_comp (@aer_inward_path_continuous f t)
    (@real_norm_metric_norm_continuous R X NX gx (ev f t))).
exact (@subclosed_compact T _ _ (@real_function_support_closed R T _)
  aer_inward_time_compact (@subsetT _ _)).
Qed.

(** Source for [aer_inward_path_bound]: blueprint ce:weights. *)
Lemma aer_inward_path_bound f t : NX (ev f t) <= N f.
Proof.
have := uniform_function_norm_bound (aer_inward_path_norm_laws f) t.
by rewrite (ger0_norm (real_seminorm_nonnegative gx.1 _)).
Qed.

(** Source for [aer_inward_path_least]: blueprint ce:weights. *)
Lemma aer_inward_path_least f c :
  (forall t, NX (ev f t) <= c) -> N f <= c.
Proof.
move=> cap.
have cn := le_trans (real_seminorm_nonnegative gx.1 _) (cap aer_inward_initial).
apply: (uniform_function_norm_least (aer_inward_path_norm_laws f) cn)=> t.
by rewrite (ger0_norm (real_seminorm_nonnegative gx.1 _)).
Qed.

(** Source for [aer_inward_path_normed]: blueprint ce:weights. *)
Theorem aer_inward_path_normed : is_real_norm N.
Proof.
split.
- constructor.
  + move=> f; exact (uniform_function_norm_nonnegative (aer_inward_path_norm_laws f)).
  + move=> c f.
    have law := uniform_function_norm_scale `|c| (aer_inward_path_norm_laws f).
    have same : (fun t => `|c|*NX (ev f t)) = (fun t => NX (ev (c *: f) t)).
      by apply: funext=> t; rewrite aer_inward_path_scale (real_seminorm_scale gx.1).
    rewrite normr_id same in law.
    exact (uniform_function_norm_unique (aer_inward_path_norm_laws _) law).
  move=> f g; apply: aer_inward_path_least=> t; rewrite aer_inward_path_add.
  exact (le_trans (real_seminorm_triangle gx.1 _ _)
    (lerD (aer_inward_path_bound f t) (aer_inward_path_bound g t))).
move=> f nil; apply: aer_inward_path_ext=> t; rewrite aer_inward_path_zero.
have law := aer_inward_path_norm_laws f; rewrite nil in law.
exact (gx.2 _ (uniform_function_norm_separates law t)).
Qed.
End InwardPath.
