(** Federer (1969), 4.5.9 (1), pp. 482 and 486: "If f is locally
    Lipschitzian, then ... S = g_# E^n".  The current S is shown to be
    the locally flat Lipschitz image of E^n under g in the sense of
    4.1.14, p. 371 (is_current_lipschitz_image): S is locally flat and
    S(phi) = [g_#(E^n restricted gamma)](phi) for every admissible
    cutoff gamma.  The localised identity of SubgraphPushforwardAction
    is combined with the cutoff formula 4.1.14, the support agreement
    4.1.15 (g = g~ on B(0, r)) and the agreement of E^n restricted the
    cube with E^n on tests supported in the cube. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  AlternatingForms CurrentSpaces CurrentSupportGeometry CurrentContraction
  SmoothTestSpaces FlatCurrentsUP CurrentLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzCutoffAction
  CurrentFlatLipschitzSupportAgreement CurrentTestFormProduct
  CurrentTestFormProductLeftSupport CurrentTestContractionSupport
  CharacteristicBoundaryTwoSidedSupport EuclideanCompactSourceSeparation
  SmoothTestEvaluation CurrentCharacteristicInteriorAgreement
  CurrentOpenConstantDensity CurrentOpenRestrictionIdentity CurrentEvaluation
  EuclideanFundamentalCurrent EuclideanCoordinateMetric LipschitzUP
  LipschitzBasic MapSliceImage EuclideanLebesgueDimensions
  OpenEuclideanCharacteristicCurrent NormalTopSlab NormalTopSlabForm
  SubgraphCurrentBoundary
  SubgraphGraphMap SubgraphShearLipschitz SubgraphLipschitzModification
  SubgraphBoxProduct SubgraphBoxTop SubgraphPushforwardAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphPushforwardImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation DZ k := (@current_test_space R h2 n setT hFullZ k).
Local Notation DX k := (@current_test_space R h2 (n + 1) setT hU k).
Local Notation sptZ k := (@current_test_support R h2 n k setT hFullZ).
Local Notation sptX k := (@current_test_support R h2 (n + 1) k setT hU).
Local Notation En := (@euclidean_fundamental_current R h2 n).
Local Notation incZ gamma := (smooth_test_inclusion
  (@current_smooth_space_laws R h2 n setT hFullZ 0%N) gamma).
Local Notation contractZ gamma := (@current_contraction R h2 n 0%N n setT
  hFullZ (incZ gamma)).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation A r hr := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ (Qo r) (@subgraph_open_cube_measurable R n r hr)).

(** Source for [subgraph_test_support_radius_target]: spt psi is
    compact (4.1.1, p. 344), hence contained in some B(0, c); used to
    choose r in Federer 4.5.9, proof of (1), p. 486.  Supporting lemma
    (supplied proof detail). *)
Lemma subgraph_test_support_radius_target k (psi : DX k) :
  exists c : R, 0 < c /\ forall y, sptX k psi y -> NX y <= c.
Proof.
exact: (norm_compact_source_radius (smooth_test_support_compact
  (@current_smooth_space_laws R h2 (n + 1) setT hU k) psi)).
Qed.

(** Source for [subgraph_test_support_radius_source]: spt gamma is
    compact (4.1.1, p. 344), hence contained in some B(0, c); used to
    choose r in Federer 4.5.9, proof of (1), p. 486.  Supporting lemma
    (supplied proof detail). *)
Lemma subgraph_test_support_radius_source k (gamma : DZ k) :
  exists c : R, 0 < c /\ forall x, sptZ k gamma x -> NZ x <= c.
Proof.
exact: (norm_compact_source_radius (smooth_test_support_compact
  (@current_smooth_space_laws R h2 n setT hFullZ k) gamma)).
Qed.

(** Source for [subgraph_ball_cube]: U(0, r) is contained in the cube
    (-r, r)^n, since |x_i| <= |x|; Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_ball_cube r x : NZ x < r -> Qo r x.
Proof.
move=> hx i; rewrite -ltr_norml.
exact: le_lt_trans (euclidean_coordinate_norm_bound i x) hx.
Qed.

(** Source for [subgraph_graph_norm_ge]: |x| <= |g(x)|, since
    p o g = 1 (Federer 4.5.9, p. 486, "p o g = 1_(R^n)") and |p| <= 1.
    Supporting lemma. *)
Lemma subgraph_graph_norm_ge (h : Z -> R) x :
  NZ x <= NX (subgraph_graph_map h x).
Proof.
by have := subgraph_projection_norm (subgraph_graph_map h x);
  rewrite subgraph_graph_projection.
Qed.

(** Source for [subgraph_cube_contraction]: (E^n restricted (-r, r)^n)
    restricted gamma = E^n restricted gamma whenever spt gamma lies in
    U(0, r), since gamma wedge psi then vanishes outside the cube
    (4.1.7, p. 356; 4.1.31(2), p. 389); Federer 4.5.9, proof of (1),
    p. 486.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_cube_contraction r (hr : 0 < r) (gamma : DZ 0) :
  (forall x, sptZ 0 gamma x -> NZ x < r) ->
  contractZ gamma (A r hr) = contractZ gamma En.
Proof.
move=> hg; apply: current_values_extensional => psi.
rewrite !current_contraction_evaluation.
have hsupp : sptZ n (@current_test_form_product R h2 n 0 n setT hFullZ
    (incZ gamma) psi) `<=` Qo r.
  move=> x hx; apply/subgraph_ball_cube/hg.
  exact: (@current_test_form_product_left_support R h2 n 0 n setT hFullZ
    gamma psi x hx).
have := current_characteristic_interior_test_agreement
  (subgraph_open_cube_measurable hr) (fun _ h => h) hsupp.
move=> hJ; apply: (eq_trans hJ).
rewrite euclidean_fundamental_current_open_restriction.
by rewrite current_open_restriction_identity.
Qed.

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation ft r := (subgraph_lipschitz_modification f r).
Local Notation g := (subgraph_graph_map f).
Local Notation gt r := (subgraph_graph_map (ft r)).

(** Source for [subgraph_modification_graph_local]: g~ is locally
    Lipschitzian, because f~ is Lipschitzian (2.2.7, p. 64); Federer
    4.5.9 (1), p. 482, and its proof, p. 486.  Supporting lemma (supplies
    the hypothesis hLocal of federer_4_5_9_1_action). *)
Lemma subgraph_modification_graph_local r (hr : 0 < r) :
  @is_locally_metric_lipschitz R EZ EX setT (gt r).
Proof.
have [L [hL hf]] := subgraph_lipschitz_modification_lipschitz hLip hr.
exact: (@metric_lipschitz_is_local R EZ EX setT _
  (subgraph_graph_metric_lipschitz hL hf)).
Qed.

(** Source for [subgraph_graph_modification_agree]: g~ = g on U(0, r),
    since f~ = f on B(0, r); Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_graph_modification_agree r x : NZ x < r -> gt r x = g x.
Proof.
by move=> hx; rewrite /subgraph_graph_map subgraph_lipschitz_modification_agree
  // ltW.
Qed.

Local Notation Push r hr := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n setT setT hFullZ hU (gt r) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hr) (A r hr)
  (@subgraph_open_cube_flat R h2 n r hr)).
Local Notation S := (@subgraph_current_boundary R h2 n f).

(** Source for [subgraph_current_boundary_locally_flat]: S is locally
    flat (4.1.12, p. 368): S restricted gamma = g~_#(E^n restricted
    (-r, r)^n) restricted gamma for spt gamma in U(0, r), a flat
    current (4.1.14, p. 371; 4.1.7); Federer 4.5.9 (1), p. 482, proof
    on p. 486.  Supporting lemma (first condition of "S = g_# E^n"). *)
Lemma subgraph_current_boundary_locally_flat :
  @is_locally_flat_current R h2 (n + 1) n setT hU S.
Proof.
move=> gamma.
have [c [hc hgc]] := subgraph_test_support_radius_target gamma.
have hr : 0 < c + 1 by rewrite addr_gt0.
have -> : @current_contraction R h2 (n + 1) 0%N n setT hU
    (smooth_test_inclusion (@current_smooth_space_laws R h2 (n + 1) setT hU
      0%N) gamma) S =
  @current_contraction R h2 (n + 1) 0%N n setT hU
    (smooth_test_inclusion (@current_smooth_space_laws R h2 (n + 1) setT hU
      0%N) gamma) (Push (c + 1) hr).
  apply: current_values_extensional => psi.
  rewrite !current_contraction_evaluation.
  apply: (federer_4_5_9_1_action hLip hr) => y.
  move=> hy; have := hgc y (@current_test_form_product_left_support R h2
    (n + 1) 0 n setT hU gamma psi y hy).
  by move=> hy'; apply: (le_lt_trans hy'); rewrite ltrDl.
apply: map_slice_contraction_flat.
exact: (CurrentFlatLipschitzPushforward.laws _ _ _ _ _ _ _ _ _ _ _ _ _ _).1.
Qed.

(** Source for [federer_4_5_9_1_pushforward]: "If f is locally
    Lipschitzian, then ... S = g_# E^n", Federer 4.5.9 (1), p. 482,
    proof on p. 486: S is the locally flat Lipschitz image of E^n under
    g in the sense of 4.1.14, p. 371.  Direct formalisation (second
    conclusion of (1)). *)
Theorem federer_4_5_9_1_pushforward :
  @is_current_lipschitz_image R h2 n (n + 1) n setT setT hFullZ hU g
    (fun _ _ => Logic.I) (federer_4_5_9_1_lipschitz hLip) En S.
Proof.
split; first exact: subgraph_current_boundary_locally_flat.
move=> phi gamma hGamma hCut.
have [c1 [hc1 hphi]] := subgraph_test_support_radius_target phi.
have [c2 [hc2 hgam]] := subgraph_test_support_radius_source gamma.
have hr : 0 < c1 + c2 by rewrite addr_gt0.
have hphir y : sptX n phi y -> NX y < c1 + c2.
  by move=> /hphi hy; apply: (le_lt_trans hy); rewrite ltrDl.
have hgamr x : sptZ 0 gamma x -> NZ x < c1 + c2.
  by move=> /hgam hx; apply: (le_lt_trans hx); rewrite ltrDr.
rewrite (federer_4_5_9_1_action hLip hr (subgraph_modification_graph_local hr)
  hphir).
have eAB := subgraph_cube_contraction hr hgamr.
have hGA : @is_flat_current R h2 n n setT hFullZ (contractZ gamma (A _ hr)).
  by rewrite eAB.
rewrite (@current_flat_lipschitz_pushforward_cutoff_action R h2 n (n + 1) n
  setT setT hFullZ hU (gt (c1 + c2)) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hr) (A _ hr)
  (@subgraph_open_cube_flat R h2 n _ hr) phi gamma hGA); last first.
  move=> x _ hx.
  have hxr : NZ x < c1 + c2.
    exact: le_lt_trans (subgraph_graph_norm_ge _ x) (hphir _ hx).
  apply: (hCut x (fundamental_current_point_in_support h2 x)).
  by rewrite -(subgraph_graph_modification_agree hxr).
move: hGA; rewrite eAB => hGA; rewrite (Prop_irrelevance hGA hGamma).
have hAgree x : @current_support R h2 n setT hFullZ n
    (contractZ gamma En) x -> gt (c1 + c2) x = g x.
  move=> hx; apply: subgraph_graph_modification_agree; apply: hgamr.
  exact: current_contraction_test_support_subset hx.
by rewrite (@current_flat_lipschitz_support_agreement R h2 n (n + 1) n setT
  setT hFullZ hU (gt (c1 + c2)) g (fun _ _ => Logic.I) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hr) (federer_4_5_9_1_lipschitz hLip) _
  hGamma hAgree).
Qed.

End SubgraphPushforwardImage.
