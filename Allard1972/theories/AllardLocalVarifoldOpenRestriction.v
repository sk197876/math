(** Allard (1972), 3.1, p. 429, and 4.2, pp. 434–435, for M = W and M = W'
    open subsets of R^n with W' ⊆ W. If V ∈ V_k(W), then the restriction
    V⌞G_k(W') of V to the open subset G_k(W') = G_k(W) ∩ π^{-1}[W'] is a
    member of V_k(W'); it is an integral varifold in W' if V is one; it
    has the same weight, the same densities and the same total first
    variation as V on the subsets of W'. The restriction is the measure
    A ↦ V(A) on the subsets A of G_k(W'), in the representation of
    varifolds in W as measures on the subtype G_k(W) of G_k(R^n).
    The total first variation of the restriction is compared with that of
    V through the compact cuts defining both (Allard 4.2) and an exhaustion
    of the open set int C ∩ W' by compact sets, C a compact subset of W;
    the passage to the limit uses Federer 2.1.5(1), p. 55. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricSubsetBackground MetricSubsetSeparability
  InnerMetricSeparability MetricClosedBalls MetricDensities MetricDensityZero PartialFunctionUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasurePushforward
  PushforwardMeasurableSets MeasureDensity MeasureDensityUP MeasureSubsetIntegral
  MeasureBoundGraphEquivalence PartialZeroExtension RestrictedUpperIntegral
  ExtendedRealOrderTopology TopologicalBorel ContinuousBorelPreimages BorelRegularMeasureUP
  RegularMeasureUP
  RegularMeasureContinuity ExtendedRealOrderLimit StieltjesContinuityPoints RadonMeasureUP
  RadonBorelRegularity CountableLocalFiniteMetricRadon IsotropyGroupTopology OpenSubspaceMeasure
  HausdorffMeasure HausdorffClosedCoverAgreement NonnegativeSum MeasureFamilySupremum
  MeasureFamilySupremumUP ExtendedRealBoundsUP MeasureApproximateTangentUP
  RestrictedApproximateTangent.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardRectifiableVarifolds AllardSetVarifold AllardFirstVariationFunctional AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalVarifoldRestriction AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenSubsetExhaustion.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).

(** Source for [metric_subset_open_image]: if G is open in a metric space
    T, then the open subsets of G with the relative metric are open in T.
    Supporting lemma. *)
Lemma metric_subset_open_image (T : metricType R) (G : set T) (O : set (metric_subset G)) :
  open G -> open O -> open (set_val @` O).
Proof.
move=> open_G open_O; rewrite openE=> _ [w hw <-].
have [e he hb] := proj1 (metricType_numDomainType.nbhs_mdistP w O)
  (open_nbhs_nbhs (conj open_O hw)).
have [e' he' hb'] := proj1 (metricType_numDomainType.nbhs_mdistP (set_val w) G)
  (open_nbhs_nbhs (conj open_G (set_valP w))).
apply: (proj2 (metricType_numDomainType.nbhs_mdistP (set_val w) _)).
have pos : 0 < Num.min e e' :> R by rewrite lt_min he he'.
exists (Num.min e e'); first exact: pos.
move=> u hu.
have hu' : G u by apply: hb'; apply: lt_le_trans hu _; rewrite ge_min lexx orbT.
exists (exist _ u (mem_set hu') : metric_subset G)=> //.
by apply: hb; apply: lt_le_trans hu _; rewrite ge_min lexx.
Qed.

(** Source for [open_set_compact_exhaustion]: an open subset G of R^n is
    the union of an increasing sequence of open sets O_j, each contained in
    a compact subset K_j of G; Allard 2.6(2) (blueprint rem:2.6(2)) applied
    to G with the relative metric, followed by finite unions. Supporting
    lemma. *)
Lemma open_set_compact_exhaustion (G : set X) : open G ->
  exists K O : nat -> set X,
    [/\ forall j, compact (K j) /\ K j `<=` G, forall j, open (O j) /\ O j `<=` K j,
      forall i j, (i <= j)%N -> O i `<=` O j & G `<=` \bigcup_j O j].
Proof.
move=> open_G.
have [D [countable_D dense_D]] := @metric_subset_separable R X G
  (@finite_inner_metric_separable R (R_n R n) _ (@euclidean_inner_productP R n) _ _
    (@coordinate_basisP R n)).
have local_G : locally_compact [set: metric_subset G] :=
  pseudometric_open_subspace_locally_compact (@euclidean_metric_locally_compact R n) open_G.
have [C [O [compact_C [open_O [_ cover_O]]]]] :=
  @separable_locally_compact_compact_open_cover R (metric_subset G) D countable_D dense_D local_G.
pose Kimg i : set X := set_val @` C i.
pose Oimg i : set X := set_val @` O i.
have compact_Kimg i : compact (Kimg i).
  apply: continuous_compact (compact_C i).
  apply: continuous_subspaceT; exact: metric_subset_inclusion_continuous.
have open_Oimg i : open (Oimg i) := metric_subset_open_image open_G (open_O i).1.
exists (fun j => \bigcup_(i < j.+1) Kimg i), (fun j => \bigcup_(i < j.+1) Oimg i); split.
- move=> j; split.
    rewrite bigcup_mkord; apply: bigsetU_compact=> i _; exact: compact_Kimg.
  by move=> x [i _ [w _ <-]]; exact: set_valP w.
- move=> j; split; first by apply: bigcup_open=> i _; exact: open_Oimg.
  by move=> x [i hi [w hw <-]]; exists i=> //; exists w=> //; exact: (open_O i).2 w hw.
- move=> i j ij x [l hl hx]; exists l=> //.
  by apply: leq_trans ij; exact: hl.
- move=> x hx; have [i _ hi] := cover_O (exist _ x (mem_set hx) : metric_subset G) Logic.I.
  by exists i=> //; exists i=> //=; exists (exist _ x (mem_set hx)).
Qed.

End OpenSubsetExhaustion.

Section AllardLocalVarifoldOpenRestriction.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables W W' : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation L' := (@metric_subset R GB (pi @^-1` W')).
Local Notation inc := (set_val : L -> GB).
Local Notation inc' := (set_val : L' -> GB).

(** Source for [allard_local_open_restrict]: Allard 3.1, p. 429: for
    V ∈ V_k(W) and W' ⊆ W open, the restriction V⌞G_k(W') regarded as a
    measure on G_k(W'), A ↦ V(A) for A ⊆ G_k(W'). Definition. *)
Definition allard_local_open_restrict (V : set L -> \bar R) : set L' -> \bar R :=
  fun A => allard_local_to_ambient V (inc' @` A).

(** Source for [allard_local_open_restrict_ambient]: Federer 2.1.2, p. 54:
    the image of V⌞G_k(W') in G_k(R^n) is the restriction of the image of
    V to π^{-1}[W']. Supporting lemma. *)
Lemma allard_local_open_restrict_ambient (V : set L -> \bar R) (S : set GB) :
  allard_local_to_ambient (allard_local_open_restrict V) S =
    allard_local_to_ambient V (S `&` pi @^-1` W').
Proof.
rewrite /allard_local_open_restrict /allard_local_to_ambient /measure_pushforward.
congr V; apply/seteqP; split=> z /=.
- move=> [w hw wz]; split; first by rewrite -wz.
  by rewrite -wz; exact: set_valP w.
- move=> [hS hW]; exists (exist _ (inc z) (mem_set hW) : L')=> //.
Qed.

(** Source for [allard_local_open_restrict_weight]: Allard 3.1, p. 429:
    ‖V⌞G_k(W')‖(B) = ‖V‖(B ∩ W'). Supporting lemma. *)
Lemma allard_local_open_restrict_weight (V : set L -> \bar R) (B : set X) :
  local_varifold_weight (allard_local_open_restrict V) B = local_varifold_weight V (B `&` W').
Proof.
rewrite /local_varifold_weight /varifold_weight /measure_pushforward.
by rewrite allard_local_open_restrict_ambient preimage_setI.
Qed.

Hypothesis sub_W : W' `<=` W.

Local Definition embed (w : L') : L :=
  exist _ (inc' w) (mem_set (sub_W (set_valP w))).

Local Lemma embed_val w : inc (embed w) = inc' w.
Proof. by []. Qed.

Local Lemma embed_inj : injective embed.
Proof. by move=> a b /(congr1 inc) /= e; apply: val_inj. Qed.

Local Lemma embed_image (A : set L') : embed @` A = inc @^-1` (inc' @` A).
Proof.
apply/seteqP; split=> z.
- by move=> [w hw <-]; exists w.
- move=> [w hw wz]; exists w=> //; apply: val_inj=> /=; exact: wz.
Qed.

(** Source for [allard_local_open_restrictE]: the value of V⌞G_k(W') on
    A ⊆ G_k(W') is the value of V on A regarded as a subset of G_k(W).
    Supporting lemma. *)
Lemma allard_local_open_restrictE (V : set L -> \bar R) (A : set L') :
  allard_local_open_restrict V A = V (embed @` A).
Proof. by rewrite embed_image. Qed.

Local Lemma embed_continuous : continuous embed.
Proof.
move=> x U hU.
have [e he hb] := proj1 (metricType_numDomainType.nbhs_mdistP (embed x) U) hU.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
by exists e=> // y hy; apply: hb; exact: hy.
Qed.

Local Lemma embed_image_inter (A B : set L') : embed @` (A `&` B) = embed @` A `&` embed @` B.
Proof.
apply/seteqP; split=> z.
- by move=> [w [hA hB] <-]; split; exists w.
- move=> [[a ha az] [b hb bz]]; exists a=> //; split=> //.
  by rewrite (embed_inj (etrans az (esym bz))).
Qed.

Local Lemma embed_image_diff (A B : set L') : embed @` (A `\` B) = embed @` A `\` embed @` B.
Proof.
apply/seteqP; split=> z.
- move=> [w [hA hB] <-]; split; first by exists w.
  by move=> [b hb /embed_inj bw]; apply: hB; rewrite -bw.
- by move=> [[a ha az] hn]; exists a=> //; split=> // hb; apply: hn; exists a.
Qed.

Hypothesis open_W' : open W'.

Local Lemma open_preimage_W' : open (pi @^-1` W').
Proof.
exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) W' open_W').
Qed.

Local Lemma embed_open (G : set L') : open G -> open (embed @` G).
Proof.
move=> open_G; rewrite openE=> z [w hw <-].
have [e he hb] := proj1 (metricType_numDomainType.nbhs_mdistP w G)
  (open_nbhs_nbhs (conj open_G hw)).
have [e' he' hb'] := proj1 (metricType_numDomainType.nbhs_mdistP (inc' w) (pi @^-1` W'))
  (open_nbhs_nbhs (conj open_preimage_W' (set_valP w))).
apply: (proj2 (metricType_numDomainType.nbhs_mdistP (embed w) _)).
have pos : 0 < Num.min e e' :> R by rewrite lt_min he he'.
exists (Num.min e e'); first exact: pos.
move=> u hu.
have hu' : (pi @^-1` W') (inc u).
  apply: hb'; apply: lt_le_trans hu _; by rewrite ge_min lexx orbT.
pose u' := (exist _ (inc u) (mem_set hu') : L').
exists u'; last by apply: val_inj.
apply: hb; apply: lt_le_trans hu _; by rewrite ge_min lexx.
Qed.

Local Lemma embed_compact_preimage (K : set L) :
  compact K -> (forall z, K z -> W' (pi (inc z))) -> compact (embed @^-1` K).
Proof.
move=> compact_K over_K.
have compact_image : compact (inc @` K).
  apply: continuous_compact compact_K.
  apply: continuous_subspaceT.
  exact: metric_subset_inclusion_continuous.
have e : embed @^-1` K = inc' @^-1` (inc @` K).
  apply/seteqP; split=> w.
  - by move=> hw; exists (embed w).
  - move=> [z hz zw]; rewrite /preimage /=.
    by have -> : embed w = z by apply: val_inj; exact: (esym zw).
rewrite e; apply: set_type_compact_preimage=> // _ [z hz <-]; exact: over_K.
Qed.

Local Notation HK := (@hausdorff_measure R X k).
Local Notation tau := (@approximate_tangent_plane R n k).
Local Notation weight V := (@local_varifold_weight R n k _ V).

(** Source for [allard_local_open_restrict_varifold]: Allard 3.1, p. 429,
    and Federer 2.2.3, p. 61, and 2.2.5, p. 62: the restriction of
    V ∈ V_k(W) to G_k(W') is a Radon measure on G_k(W'), hence a member of
    V_k(W'). *)
Theorem allard_local_open_restrict_varifold (V : set L -> \bar R) :
  @allard_local_varifold R n k W V ->
  @allard_local_varifold R n k W' (allard_local_open_restrict V).
Proof.
move=> [measure_V radon_V].
have measure_V' : is_measure (allard_local_open_restrict V).
  exact: (open_subspace_measure_is_measure (pi @^-1` W')
    (measure_pushforward_is_measure inc measure_V)).
have regular_V := radon_borel_regular measure_V radon_V.
have regular_V' : is_borel_regular_measure (allard_local_open_restrict V).
  split.
  - move=> O open_O A.
    rewrite !allard_local_open_restrictE embed_image_inter embed_image_diff.
    exact: (radon_open_measurable radon_V (embed_open open_O)).
  - move=> A.
    have [B [sub_B [borel_B value_B]]] := borel_regular_cover regular_V (embed @` A).
    exists (embed @^-1` B); split; [|split].
    + by move=> w hw; apply: sub_B; exists w.
    + exact: (continuous_borel_preimage embed_continuous borel_B).
    + apply/eqP; rewrite eq_le; apply/andP; split.
        by apply: (measure_mono measure_V')=> w hw; apply: sub_B; exists w.
      rewrite !allard_local_open_restrictE value_B; apply: (measure_mono measure_V).
      by move=> _ [w hw <-].
have local_L' : locally_compact [set: L'] :=
  pseudometric_open_subspace_locally_compact (@grassmann_bundle_locally_compact R n k)
    open_preimage_W'.
have finite_V' K : compact K -> (allard_local_open_restrict V K < +oo)%E.
  move=> compact_K; rewrite allard_local_open_restrictE.
  apply: (radon_compact_finite radon_V).
  apply: continuous_compact compact_K.
  apply: continuous_subspaceT; exact: embed_continuous.
have [D [countable_D dense_D]] :=
  @metric_subset_separable R GB (pi @^-1` W') (@grassmann_bundle_separable R n k).
have [C [U [compact_C [open_U [cover_C cover_U]]]]] :=
  @separable_locally_compact_compact_open_cover R L' D countable_D dense_D local_L'.
split=> //.
apply: (@countable_locally_finite_metric_radon R L' _ C U measure_V' regular_V' local_L'
  finite_V' compact_C cover_C)=> //.
move=> j; split; first exact: (open_U j).1.
apply: le_lt_trans (finite_V' _ (compact_C j)).
exact: (measure_mono measure_V') (open_U j).2.
Qed.

(** Source for [allard_local_open_restrict_weight_agree]: Allard 3.1,
    p. 429: ‖V⌞G_k(W')‖(B) = ‖V‖(B) for B ⊆ W'. Supporting lemma. *)
Lemma allard_local_open_restrict_weight_agree (V : set L -> \bar R) (B : set X) :
  B `<=` W' -> weight (allard_local_open_restrict V) B = weight V B.
Proof.
move=> sub_B; rewrite allard_local_open_restrict_weight.
by congr (weight V _); apply/seteqP; split=> x; [case | move=> hx; split=> //; exact: sub_B].
Qed.

(** Source for [allard_local_open_restrict_density]: Federer 2.10.19,
    p. 181: at a point y of W' the densities of ‖V⌞G_k(W')‖ and ‖V‖
    agree. *)
Theorem allard_local_open_restrict_density (V : set L -> \bar R) (y : X) (c : \bar R) :
  W' y ->
  partial_function_graph (metric_density k (weight (allard_local_open_restrict V))) y c <->
    partial_function_graph (metric_density k (weight V)) y c.
Proof.
move=> hy; apply: (allard_density_local_agreement k open_W' hy)=> A sub_A.
exact: allard_local_open_restrict_weight_agree.
Qed.

(** Source for [allard_local_open_restrict_with_density]: Federer 2.4.10,
    p. 85: the image of V⌞G_k(W') in G_k(R^n) is the restriction of the
    image of V to the open set π^{-1}[W'], so their integrals over subsets
    of π^{-1}[W'] agree. Supporting lemma. *)
Lemma allard_local_open_restrict_with_density (V : set L -> \bar R)
    (w : partial_function GB (extended_real_line R)) (A : set GB) :
  @allard_local_varifold R n k W V -> A `<=` pi @^-1` W' ->
  measure_with_density (allard_local_to_ambient (allard_local_open_restrict V)) w A =
    measure_with_density (allard_local_to_ambient V) w A.
Proof.
move=> [measure_V radon_V] sub_A.
pose B := pi @^-1` W'.
pose M := allard_local_to_ambient V.
have as_restriction : allard_local_to_ambient (allard_local_open_restrict V) =
    measure_restrict M B.
  apply: funext=> S; rewrite allard_local_open_restrict_ambient /measure_restrict setIC.
  by [].
have measurable_B : measure_measurable M B.
  apply: pushforward_measurable_from_preimage.
  apply: (radon_open_measurable radon_V).
  apply: open_comp; last exact: open_preimage_W'.
  move=> z _; exact: (@metric_subset_inclusion_continuous R GB (pi @^-1` W) z).
have measure_M : is_measure M := measure_pushforward_is_measure inc measure_V.
rewrite as_restriction !(measure_with_density_laws _ w A) /measure_subset_upper_integral
  (@restricted_upper_integral_zero_extension R GB M measure_M B _ measurable_B).
apply: measure_upper_integral_graph_equivalent=> z a.
case: (pselect (B z))=> hz.
- exact: (@partial_function_zero_extension_on GB (extended_real_line R)
    0 B (partial_function_zero_extension 0 A w) z a hz).
- have hn : ~ A z by move=> ha; exact: hz (sub_A z ha).
  by rewrite (@partial_function_zero_extension_off GB (extended_real_line R)
    0 B (partial_function_zero_extension 0 A w) z a hz)
    (@partial_function_zero_extension_off GB (extended_real_line R) 0 A w z a hn).
Qed.

(** A measure restricted to a set without points near a has density zero
    at a. *)
Local Lemma restricted_density_far (A : set X) (a : X) (d : R) :
  0 < d -> (forall x, mdist a x < d -> ~ A x) ->
  partial_function_graph (metric_density k (measure_restrict HK A)) a 0%E.
Proof.
move=> d0 far.
have measure_H := @hausdorff_measure_is_measure R X k.
have measure_A := measure_restrict_is_measure measure_H A.
apply/(metric_density_zero_iff_upper_zero k a measure_A).
apply/(metric_upper_density_zero_iff_small k a measure_A)=> e e0.
exists d; split=> // r /andP [r0 rd].
rewrite /metric_ball_density /measure_restrict.
have -> : A `&` metric_closed_ball a r = set0.
  apply/seteqP; split=> x // [Ax ball_x].
  by apply: (far x _ Ax); exact: le_lt_trans ball_x rd.
by rewrite (measure_empty measure_H) mul0e lee_fin ltW.
Qed.

(** Source for [open_part_tangent_plane]: Federer 2.10.19(4), p. 181,
    and 3.2.16, p. 252: Tan^k(H^k⌞(E ∩ W'), x) = Tan^k(H^k⌞E, x) for x in
    the open set W', since H^k⌞(E ∖ W') has density zero at x. Supporting
    lemma. *)
Local Lemma open_part_tangent_plane (E : set X) (x : X) (S : projection_grassmann R n k) :
  W' x ->
  (partial_function_graph (tau (measure_restrict HK (E `&` W'))) x S <->
    partial_function_graph (tau (measure_restrict HK E)) x S).
Proof.
move=> hx.
have measure_H := @hausdorff_measure_is_measure R X k.
have [d d0 ball_W'] : exists2 d : R, 0 < d & forall y, mdist x y < d -> W' y.
  have nbhs_W' : nbhs x W' by apply: open_nbhs_nbhs; split.
  have /nbhs_ballP [d d0 ball_sub] := nbhs_W'.
  by exists d=> // y xy; apply: ball_sub; rewrite -ball_normE /= -inner_metric_distanceE.
have far : partial_function_graph
    (metric_density k (measure_restrict HK (E `\` (E `&` W')))) x 0%E.
  apply: (restricted_density_far d0)=> y xy [Ey outside].
  by apply: outside; split; last exact: ball_W' y xy.
have EW_E : E `&` W' `<=` E by move=> y [].
have equal_E := @restricted_approximate_tangent_equal R _ _
  (inner_norm_real_norm (@euclidean_inner_productP R n)) k HK (E `&` W') E x measure_H EW_E far.
by rewrite !approximate_tangent_planeE equal_E.
Qed.

(** Source for [allard_local_open_restrict_integral]: Allard 3.5, p. 431,
    with M = W and M = W': if V = Σ_i c_i v(E_i) is an integral varifold
    in W, then V⌞G_k(W') = Σ_i c_i v(E_i ∩ W') is an integral varifold in
    W'. *)
Theorem allard_local_open_restrict_integral (V : set L -> \bar R) :
  @is_local_integral_varifold R n k W V ->
  @is_local_integral_varifold R n k W' (allard_local_open_restrict V).
Proof.
move=> [is_V [c [E [c_pos E_W measurable_E rect_E decomposition]]]].
have measure_H := @hausdorff_measure_is_measure R X k.
have measurable_W' : measure_measurable HK W'.
  apply: (borel_regular_borel_measurable measure_H (hausdorff_measure_borel_regular X k)).
  exact: open_borel_set.
split; first exact: allard_local_open_restrict_varifold.
exists c, (fun i => E i `&` W'); split=> //.
- move=> i; have := measure_measurable_intersection measure_H (measurable_E i) measurable_W'.
  exact.
- move=> i K compact_K K_W'.
  have -> : E i `&` W' `&` K = E i `&` K.
    apply/seteqP; split=> x; first by move=> [[]].
    by move=> [Ex Kx]; split=> //; split=> //; exact: K_W'.
  exact: rect_E i K compact_K (subset_trans K_W' sub_W).
move=> A; rewrite allard_local_open_restrictE decomposition.
congr (nonnegative_sum _ _); apply: funext=> i; congr (_ * _)%E.
rewrite /set_varifold; congr HK; apply/seteqP; split=> x.
- move=> [Ex [S [tangent_E [z [w hw <-] zx]]]].
  have hx : W' x.
    have hw' : W' (pi (inc (embed w))) := set_valP w.
    by rewrite zx in hw'.
  split; first by split.
  exists S; split; first exact/(open_part_tangent_plane _ _ hx).
  by exists w.
- move=> [[Ex hx] [S [tangent_EW [w hw wx]]]].
  split=> //; exists S; split; first exact/(open_part_tangent_plane _ _ hx).
  by exists (embed w); first exists w.
Qed.

Local Notation variation U Z := (@allard_local_total_first_variation R n k U Z).

(** Source for [allard_local_open_restrict_cut]: Allard 4.2, pp. 434–435:
    over a subset C of W' the cuts of V⌞G_k(W') and V agree. Supporting
    lemma. *)
Lemma allard_local_open_restrict_cut (V : set L -> \bar R) (C : set X) :
  C `<=` W' -> allard_local_base_cut (allard_local_open_restrict V) C = allard_local_base_cut V C.
Proof.
move=> sub_C; apply: funext=> A.
rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward /measure_restrict.
rewrite allard_local_open_restrictE; congr V; apply/seteqP; split=> z.
- by move=> [w hw <-].
- move=> [hC hA].
  have hz : W' (pi (inc z)) := sub_C _ hC.
  exists (exist _ (inc z) (mem_set hz) : L'); first by split.
  exact: val_inj.
Qed.

(** Source for [allard_local_open_restrict_variation]: Allard 4.2,
    pp. 434–435: ‖δ(V⌞G_k(W'))‖(B) = ‖δV‖(B) for B ⊆ W'. Each compact cut
    of V⌞G_k(W') is a compact cut of V. Conversely, if C is a compact
    subset of W, the open set int C ∩ W' is exhausted by an increasing
    sequence of open sets O_j with compact closures K_j in int C ∩ W'; on
    B ∩ O_j both total variations are computed from the cut over K_j, and
    ‖δ(V⌞C)‖(B ∩ int C) is the limit of ‖δ(V⌞C)‖(B ∩ O_j) by Federer
    2.1.5(1), p. 55. *)
Theorem allard_local_open_restrict_variation (V : set L -> \bar R) (B : set X) :
  @allard_local_varifold R n k W V -> B `<=` W' ->
  variation W' (allard_local_open_restrict V) B = variation W V B.
Proof.
move=> is_V sub_B.
have is_V' := allard_local_open_restrict_varifold is_V.
have measure_V' := allard_local_total_first_variation_is_measure is_V'.
apply/eqP; rewrite eq_le; apply/andP; split.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> a [C [[compact_C sub_C] ->]].
  rewrite allard_local_open_restrict_cut //.
  exact: (@measure_family_supremum_component R X (set X)
    [set C : set X | compact C /\ C `<=` W]
    (fun D => measure_restrict (total_first_variation (allard_local_base_cut V D)) (interior D))
    C B (conj compact_C (subset_trans sub_C sub_W))).
apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
move=> a [C [[compact_C sub_C] ->]].
have is_cut := allard_local_base_cut_varifold is_V compact_C sub_C.
have measure_cut := total_first_variation_is_measure is_cut.
have regular_cut := borel_regular_is_regular measure_cut
  (total_first_variation_borel_regular is_cut).
have open_G : open (interior C `&` W') := openI (open_interior C) open_W'.
have [K [O [K_G open_O O_mono O_cover]]] := open_set_compact_exhaustion open_G.
pose A j := B `&` O j.
have A_mono i j : (i <= j)%N -> A i `<=` A j.
  by move=> ij x [hB hO]; split=> //; exact: O_mono ij x hO.
have A_C j : A j `<=` interior C.
  by move=> x [_ hO]; exact: ((K_G j).2 x ((open_O j).2 x hO)).1.
have A_union : \bigcup_j A j = interior C `&` B.
  apply/seteqP; split=> x.
    by move=> [j _ hA]; split; [exact: A_C hA | exact: hA.1].
  move=> [hC hB]; have [j _ hO] := O_cover x (conj hC (sub_B x hB)).
  by exists j.
have increases := regular_measure_continuity_below measure_cut regular_cut A_mono.
rewrite /measure_restrict -A_union.
apply: (extended_increases_to_le_bound increases)=> j.
have compact_K := (K_G j).1.
have K_W' : K j `<=` W' by move=> x hx; exact: ((K_G j).2 x hx).2.
have K_W : K j `<=` W := subset_trans K_W' sub_W.
have A_K : A j `<=` interior (K j).
  move=> x [_ hO].
  exact: (filterS (open_O j).2 (open_nbhs_nbhs (conj (open_O j).1 hO))).
rewrite -(@allard_local_total_first_variationE R n k W V is_V C (A j) compact_C sub_C (A_C j)).
rewrite (@allard_local_total_first_variationE R n k W V is_V (K j) (A j) compact_K K_W A_K).
rewrite -(allard_local_open_restrict_cut V K_W').
rewrite -(@allard_local_total_first_variationE R n k W' _ is_V' (K j) (A j) compact_K K_W' A_K).
by apply: (measure_mono measure_V')=> x [hB _].
Qed.

End AllardLocalVarifoldOpenRestriction.
