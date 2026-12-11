(** Allard (1972), proof of 6.1, pp. 456–457. Facts on a varifold V in an
    open subset W of R^n used in the proof of 6.1: the weight ||V|| is finite
    on compact subsets of W; open and closed subsets of G_k(R^n) are
    measurable for V; restricting V to {(x, S) : (x, S) ∈ D} restricts its
    image in G_k(R^n) to D; the restriction of V to a superlevel set
    {(x, S) : f(x) > r} of a continuous function f is a member of V_k(W).
    We also define the tilt integral ∫_{B × G(n,k)} ||S − T|| dV(x, S) of
    Allard 6.1(6), as an upper integral (Federer 2.4.2; the integrand is
    continuous), and compare it for restrictions and for varifolds which agree
    over an open set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward MeasureFiniteClosure PushforwardMeasurableSets TopologicalBorel
  RadonMeasureUP IsotropyGroupTopology PartialFunctionUP ExtendedRealOrderTopology
  MeasureSubsetIntegral SummableRealFunctionUP HomSpaceTopology EuclideanHomOperator
  RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldRestriction AllardSliceSelection AllardSliceVariationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSplittingLocal.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation inc := (set_val : L -> GB).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).

(** Source for [allard_tilt_integral]: the integral
    ∫_{B × G(n,k)} ||S − T|| dV(x, S) of Allard 6.1(6), p. 456, with the
    operator norm ||·|| of Allard 2.2, as an upper integral. Definition. *)
Definition allard_tilt_integral (V : set L -> \bar R) (T : G) (B : set X) : \bar R :=
  measure_subset_upper_integral (ambient V) (pi @^-1` B)
    (real_total_integrand (fun z : GB =>
      @euclidean_operator_norm R n n ((set_val z.2 : Hom E E) - set_val T))).

Local Lemma ambient_is_measure (V : set L -> \bar R) :
  @allard_local_varifold R n k W V -> is_measure (ambient V).
Proof. by move=> [measure_V _]; exact: measure_pushforward_is_measure. Qed.

(** Source for [allard_local_weight_finite]: Allard 3.1, p. 429: ||V|| is
    finite on compact subsets of W, because V is a Radon measure on G_k(W)
    and C × G(n,k) is compact. Supporting lemma. *)
Lemma allard_local_weight_finite (V : set L -> \bar R) (C : set X) :
  @allard_local_varifold R n k W V -> compact C -> C `<=` W -> (weight V C < +oo)%E.
Proof.
move=> [_ radon_V] compact_C C_W.
have compact_CG : compact (C `*` [set: G] : set GB).
  exact: (compact_setX compact_C (@projection_grassmann_compact R n k)).
have sub : (C `*` [set: G] : set GB) `<=` pi @^-1` W by move=> z [hz _]; exact: C_W.
have compact_L := set_type_compact_preimage compact_CG sub.
rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
have -> : inc @^-1` (pi @^-1` C) = set_val @^-1` (C `*` [set: G] : set GB).
  by apply/seteqP; split=> z /=; [move=> hz; split | case].
exact: (radon_compact_finite radon_V compact_L).
Qed.

(** Source for [allard_ambient_open_measurable]: open subsets of G_k(R^n)
    are measurable for V, Allard 3.1 and Federer 2.2.3. Supporting lemma. *)
Lemma allard_ambient_open_measurable (V : set L -> \bar R) (D : set GB) :
  @allard_local_varifold R n k W V -> open D -> measure_measurable (ambient V) D.
Proof.
move=> [_ radon_V] open_D; apply: pushforward_measurable_from_preimage.
apply: (radon_open_measurable radon_V).
exact: (continuousP (inc : L -> GB)).1 (@set_type_val_continuous GB (pi @^-1` W)) D open_D.
Qed.

(** Source for [allard_ambient_closed_measurable]: closed subsets of
    G_k(R^n) are measurable for V. Supporting lemma. *)
Lemma allard_ambient_closed_measurable (V : set L -> \bar R) (D : set GB) :
  @allard_local_varifold R n k W V -> closed D -> measure_measurable (ambient V) D.
Proof.
move=> is_V closed_D.
have := measure_measurable_complement
  (allard_ambient_open_measurable is_V (closed_openC closed_D)).
by rewrite setCK.
Qed.

(** Source for [allard_ambient_restrict]: the image in G_k(R^n) of the
    restriction of V to D is the restriction of the image of V to D.
    Supporting lemma. *)
Lemma allard_ambient_restrict (V : set L -> \bar R) (D : set GB) :
  ambient (measure_restrict V (inc @^-1` D)) = measure_restrict (ambient V) D.
Proof.
apply: funext=> B.
by rewrite /allard_local_to_ambient /measure_pushforward /measure_restrict preimage_setI.
Qed.

(** Source for [allard_superlevel_local_varifold]: for continuous f the
    restriction of V to {(x, S) : f(x) > r} belongs to V_k(W), Allard 3.1.
    Supporting lemma. *)
Lemma allard_superlevel_local_varifold (V : set L -> \bar R) (f : X -> R) (r : R) :
  @allard_local_varifold R n k W V -> continuous (f : X -> S) ->
  @allard_local_varifold R n k W (allard_superlevel_varifold V f r).
Proof.
move=> is_V continuous_f; apply: allard_local_varifold_restrict=> //.
apply: open_borel_set.
have continuous_g : continuous (fun z : L => (f (pi (inc z)) : S)).
  move=> z.
  have inner := continuous_comp (@set_type_val_continuous GB (pi @^-1` W) z)
    (@grassmann_bundle_point_continuous R n k (inc z)).
  exact: (continuous_comp inner (continuous_f _)).
have -> : [set z : L | r < f (inc z).1] =
    (fun z : L => (f (pi (inc z)) : S)) @^-1` [set s : S | r < (s : R)] by [].
apply: (continuousP _).1 continuous_g _ _.
exact: open_gt.
Qed.

Local Lemma operator_norm_ge0 (z : GB) (T : G) :
  (0 <= ((@euclidean_operator_norm R n n ((set_val z.2 : Hom E E) - set_val T))%:E))%E.
Proof. by rewrite lee_fin; exact: hom_operator_norm_nonnegative. Qed.

(** Source for [allard_tilt_restrict_le]: the tilt integral of the
    restriction of V to an open set D over B does not exceed that of V over
    B' ⊇ B. Supporting lemma. *)
Lemma allard_tilt_restrict_le (V : set L -> \bar R) (D : set GB) (T : G) (B B' : set X) :
  @allard_local_varifold R n k W V -> open D -> B `<=` B' ->
  (allard_tilt_integral (measure_restrict V (inc @^-1` D)) T B <=
    allard_tilt_integral V T B')%E.
Proof.
move=> is_V open_D BB'; rewrite /allard_tilt_integral allard_ambient_restrict.
rewrite !allard_subset_upper_real.
apply: (allard_subset_upper_restrict (ambient_is_measure is_V)).
- exact: allard_ambient_open_measurable.
- by move=> z; exact: BB'.
- by move=> z; exact: operator_norm_ge0.
Qed.

(** Source for [allard_tilt_agree]: if V and V' agree over an open set O,
    their tilt integrals over a closed set B ⊆ O agree. Supporting lemma. *)
Lemma allard_tilt_agree (V V' : set L -> \bar R) (O : set X) (T : G) (B : set X) :
  @allard_local_varifold R n k W V -> @allard_local_varifold R n k W V' ->
  allard_local_agree_over V V' O -> closed B -> B `<=` O ->
  allard_tilt_integral V T B = allard_tilt_integral V' T B.
Proof.
move=> is_V is_V' agree closed_B B_O.
have closed_P : closed (pi @^-1` B).
  exact: preimage_closed (fun z _ => @grassmann_bundle_point_continuous R n k z) closed_B.
apply: allard_subset_upper_agree.
- exact: ambient_is_measure.
- exact: ambient_is_measure.
- exact: allard_ambient_closed_measurable.
- exact: allard_ambient_closed_measurable.
- move=> A A_P; apply: (allard_local_ambient_agree agree)=> z hz.
  exact: B_O (A_P z hz).
Qed.

End AllardSplittingLocal.
