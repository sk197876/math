(** OpenAI (2026), Proposition 7.4. Completeness in the uniform norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathComplete.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Local Notation Y := (real_norm_metric_space gx).
Local Notation E := (real_norm_metric_space G).
Local Notation at0 := (fun t (f : E) => (ev f t : Y)).


(** Source for [aer_inward_path_distance]: blueprint ce:weights.
    Evaluation at any time decreases distances. *)
Lemma aer_inward_path_distance (f g : E) (t : T) :
  mdist (at0 t f) (at0 t g) <= mdist f g.
Proof.
have := @aer_inward_path_bound R X NX gx (f-g) t.
by rewrite aer_inward_path_sub.
Qed.

(** Source for [aer_inward_path_uniform]: blueprint ce:weights.
    A Cauchy filter with a pointwise limit converges uniformly.
    This is the vector-valued version of the argument of
    Federer (1969), 2.5.16, p. 110. *)
Lemma aer_inward_path_uniform (F : set_system E) (h : T -> Y) :
  ProperFilter F -> cauchy F ->
  (forall t, at0 t @ F --> h t) ->
  forall e : R, 0 < e -> exists2 B, F B &
    forall f, B f -> forall t, mdist (at0 t f) (h t) <= e.
Proof.
move=> pf cf limit e ep.
have ff : Filter F := @filter_filter E F pf.
have half : 0 < e/2 by rewrite divr_gt0.
have [c ball0] := (@cauchyP R E F pf).1 cf (e/2) half.
exists (ball c (e/2))=> // f inside t.
apply/ler_addgt0Pr=> d dp.
have nb : nbhs (h t) [set y : Y | mdist (h t) y < d].
  apply: (metricType_numDomainType.nbhs_mdistP (h t) _).2.
  by exists d.
have point := limit t _ nb.
have [g [near hit]] := @filter_ex E F pf _ (@filterI E F ff _ _ ball0 point).
have edge : mdist (at0 t g) (h t) < d by rewrite metric_sym; exact hit.
have close : mdist f g < e.
  move: inside near; rewrite !ballEmdist /= => a b.
  apply: (le_lt_trans (metric_triangle f c g)).
  by rewrite metric_sym (splitr e); exact (ltrD a b).
apply: (le_trans (metric_triangle _ (at0 t g) _)).
exact (lerD (le_trans (aer_inward_path_distance f g t) (ltW close)) (ltW edge)).
Qed.

(** Source for [aer_inward_path_complete]: blueprint ce:weights.
    For complete target spaces the space of continuous paths
    is complete. *)
Theorem aer_inward_path_complete :
  is_complete_metric_space Y -> is_complete_metric_space E.
Proof.
move=> full F pf cf.
have ff : Filter F := @filter_filter E F pf.
have point t : exists y : Y, at0 t @ F --> y.
  have hc := @distance_nonincreasing_cauchy_image R E Y (at0 t) F pf
    (fun f g => aer_inward_path_distance f g t) cf.
  exact (full _ (@fmap_proper_filter E Y (at0 t) F pf) hc).
have [h lim] := choice point.
have uniform := @aer_inward_path_uniform F h pf cf lim.
have cont : continuous h.
  move=> t U nb.
  have [e ep into] := (metricType_numDomainType.nbhs_mdistP (h t) U).1 nb.
  have third : 0 < e/3 by rewrite divr_gt0.
  have [B fb cap] := uniform _ third.
  have [f bf] := @filter_ex E F pf _ fb.
  have nb1 : nbhs (at0 t f) [set y : Y | mdist (at0 t f) y < e/3].
    apply: (metricType_numDomainType.nbhs_mdistP (at0 t f) _).2.
    by exists (e/3).
  have near := @aer_inward_path_continuous R X NX gx f t _ nb1.
  apply: (@filterS T (nbhs t) _ _ _ _ near)=> s hs; apply: into.
  have left : mdist (h t) (at0 t f) <= e/3 by rewrite metric_sym; exact (cap f bf t).
  have mid : mdist (at0 t f) (at0 s f) < e/3 := hs.
  have right := cap f bf s.
  apply: (le_lt_trans (metric_triangle _ (at0 t f) _)).
  apply: (le_lt_trans (lerD (lexx _) (metric_triangle _ (at0 s f) _))).
  by apply: (lt_le_trans (ler_ltD left (ltr_leD mid right))); lra.
pose v : E := @aer_inward_path_of R X NX gx h cont.
exists v=> U nb.
have [e ep into] := (metricType_numDomainType.nbhs_mdistP v U).1 nb.
have positive : 0 < e := ep.
have [B fb cap] := uniform _ (divr_gt0 positive (ltr0n R 2)).
apply: (@filterS E F ff _ _ _ fb)=> f bf; apply: into.
have le : N (v-f) <= e/2.
  apply: aer_inward_path_least=> t; rewrite aer_inward_path_sub (real_seminorm_subtract gx.1).
  exact (cap f bf t).
change (is_true (N (v-f) < e)).
by lra.
Qed.
End InwardPathComplete.
