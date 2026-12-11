(** Allard (1972), 2.8(4), printed p. 428; blueprint al:2.8(4),
    new:rectifiable_equiv and al:2.8(4)(a)(b), with U = R^n.
    [is_allard_rectifiable] is Allard's definition: E has finite H^k
    measure, and there are T_i in G(n,k) and maps F_i : im T_i -> R^n of
    class one with T_i o F_i the identity of im T_i whose images contain H^k
    almost all of E. The H^k measurability assumed in 2.8(4)(a)(b) is a
    separate hypothesis.

    [new_rectifiable_equiv] shows, for k <= n (Allard 2.1, p. 420), that
    this is (H^k,k) rectifiability in the sense of Federer 3.2.14, p. 252.
    The first implication covers the image of each F_i by countably many
    Lipschitz images of subsets of R^k. The second uses Federer 3.2.29,
    p. 267, the orthogonal graph charts of Federer 3.1.19, p. 231, and the
    sections of AllardClassOneSectionExtension.v. [allard_2_8_4_a] and
    [allard_2_8_4_b] then follow from the results on locally rectifiable
    sets in AllardRectifiableDensity.v, AllardRectifiableVarifolds.v and
    AllardTangentMeasurability.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations GrassmannSubspaces FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric InnerProductRestriction
  SubspaceCarrier TensorUP Hom PartialFunctionUP MetricDensities
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  BorelRegularMeasureUP TopologicalBorel HausdorffMeasure RectifiableSetUP
  NormClassOneUP RealNormUP NormDifferentialUP NormRegularity
  NormRegularityLinearMaps NormFiniteLinearBound InnerRestrictedNorm
  GrassmannHomogeneousSpace LipschitzUP ClassOneCountableLipschitzCover
  EuclideanLipschitzRectifiableImage CountablyRectifiableUnions
  HilbertFormCompactness HausdorffClosedCoverAgreement MeasurableFunctionUP
  NormRegularityOperations NormOpenDomainLaws NormBoundedLinearTopology
  FiniteNormEquivalence CountableOpenBaseUP CountableBaseLindelof EuclideanLebesgueHaar
  CountableDefaultEnumeration EuclideanSubmanifoldUP SubmanifoldChartsUP
  SubmanifoldStraighteningCoordinates SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationGraph RectifiableManifoldCoverUP
  RectifiableManifoldCharacterisation AdjointUP OrthogonalMaps InnerRestrictedNorm.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces
  AllardRectifiableVarifolds AllardTangentMeasurability AllardRectifiableDensity
  AllardSetVarifold AllardClassOneSectionExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Rectifiability.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation HK := (@hausdorff_measure R RnM k).
Local Notation im := (fun S : GA => grassmann_val (@projector_subspace R n k S)).
Local Notation Rk := (R_n R k).
Local Notation hBk := (@euclidean_inner_productP R k).
Local Notation hNk := (inner_norm_real_norm hBk).
Local Notation Nn := (inner_norm hBn).
Local Notation hNn := (inner_norm_real_norm hBn).
Local Notation Sec := {S : GA & subspace_space (im S) -> RnM}.

(** Source for [allard_class_one_section]: Allard 2.8(4), p. 428: F_i is
    defined on all of im T_i, is of class one there, and satisfies
    T_i(F_i(z)) = z. Domain and target are their respective inner-product
    vector spaces; the restricted inner product makes the class-one condition
    on im T_i explicit. Definition. *)
Definition allard_class_one_section (S : GA)
    (F : subspace_space (im S) -> RnM) : Prop :=
  norm_class_one
    (inner_norm (@restricted_inner_productP R Rn
      (@euclidean_inner_product R n) hBn (im S)))
    (inner_norm hBn) setT F /\
  forall z, (set_val S : Hom Rn Rn) (F z) = subspace_val z.

(** Source for [is_allard_rectifiable]: Allard 2.8(4), p. 428; blueprint
    al:2.8(4). E has finite H^k measure, and there are selected members T_i
    of G(n,k) with class-one total section maps F_i : im T_i -> R^n satisfying
    T_i(F_i(z)) = z such that H^k almost all of E is covered by their images.
    The images are indexed by nat, hence countable. The H^k measurability
    needed later is deliberately not included here. Definition. *)
Definition is_allard_rectifiable (E : set RnM) : Prop :=
  (HK E < +oo)%E /\
  exists (T : nat -> GA)
    (F : forall i, subspace_space (im (T i)) -> RnM),
    (forall i, @allard_class_one_section (T i) (F i)) /\
    HK (E `\` \bigcup_(i in @setT nat) [set y | exists z, F i z = y]) = 0%E.

(** Source for [allard_rectifiable_finite]: Allard 2.8(4), p. 428: finite
    H^k mass is part of Allard rectifiability. Supporting projection. *)
Lemma allard_rectifiable_finite (E : set RnM) : is_allard_rectifiable E -> (HK E < +oo)%E.
Proof. by move=> [hE _]. Qed.

(** Source for [allard_section_image_countably_rectifiable]: blueprint
    new:rectifiable_equiv, first half of the proof: the image of a class-one
    section F : im T -> R^n is countably k rectifiable. An orthogonal map
    f : R^k -> R^n with image im T (Federer 1.6.2, p. 24) gives the
    class-one map F o f on R^k with the same image; its countable Lipschitz
    cover (supporting Federer 3.2.29, p. 268) and the Lipschitz-image laws
    of Federer 3.2.14, p. 251, give countable rectifiability. Supporting
    lemma. *)
Lemma allard_section_image_countably_rectifiable (S : GA)
    (F : subspace_space (im S) -> RnM) :
  @allard_class_one_section S F ->
  is_countably_m_rectifiable k [set y | exists z, F z = y].
Proof.
move=> [hF _].
pose W := grassmann_val (@projector_subspace R n k S).
pose NW := inner_norm (@restricted_inner_productP R Rn
  (@euclidean_inner_product R n) hBn W).
pose hNW := inner_norm_real_norm (@restricted_inner_productP R Rn
  (@euclidean_inner_product R n) hBn W).
have [f [_ hfim]] := grassmann_orthogonal_frame
  (@euclidean_inner_productP R k) hBn (@coordinate_basisP R k) (@projector_subspace R n k S).
pose L : Hom (R_n R k) (subspace_space W) :=
  hom_of_linear (linear_comp (subspace_retraction W) f).
have hLb : norm_bounded_linear (inner_norm (@euclidean_inner_productP R k)) NW L.
  exact: (@norm_finite_linear_bounded R (R_n R k) (subspace_space W)
    (inner_norm (@euclidean_inner_productP R k)) NW
    (inner_norm_real_norm (@euclidean_inner_productP R k)) hNW k
    (@coordinate_basis R k) (@coordinate_basisP R k) L).
have hF1 : norm_class hNW (inner_norm_real_norm hBn) setT F 1.
  exact: (norm_class_firstP hNW (inner_norm_real_norm hBn) setT F).2 hF.
pose g := fun u : R_n R k => F (L u).
have hg : norm_class_one (inner_norm (@euclidean_inner_productP R k))
    (inner_norm hBn) setT g.
  apply: (norm_class_firstP (inner_norm_real_norm (@euclidean_inner_productP R k))
    (inner_norm_real_norm hBn) setT g).1.
  exact: (@norm_class_precompose_linear R (R_n R k) (subspace_space W) Rn
    (inner_norm (@euclidean_inner_productP R k)) NW (inner_norm hBn)
    (inner_norm_real_norm (@euclidean_inner_productP R k)) hNW
    (inner_norm_real_norm hBn) setT F L 1 hLb hF1).
have [C [hCc [hCcov hCU]]] := @class_one_countable_finite_lipschitz_cover R k n g hg.
have hImage : [set y | exists z, F z = y] = \bigcup_(U in C) (g @` U).
  apply/seteqP; split.
  - move=> y [z <-].
    have [u hu] := (hfim (subspace_val z)).1 (subspace_valP z).
    have [U hU hUu] := hCcov u Logic.I.
    exists U => //; exists u => //.
    rewrite /g /L hom_of_linearE /=; congr F.
    apply: subspace_val_injective.
    have hW := subspace_valP z; rewrite -hu in hW.
    by rewrite -hu -[LHS]/(subspace_inclusion W (subspace_retraction W (f u)))
      subspace_retraction_on.
  - by move=> y [U _ [u _ <-]]; exists (L u).
rewrite hImage.
apply: countably_rectifiable_countable_union=> // U hU.
have [_ [_ [M [hM hMb]]]] := hCU U hU.
apply: euclidean_lipschitz_image_countably_rectifiable.
exists (M + 1); split.
  by apply: le_lt_trans hM _; rewrite ltrDl ltr01.
split; first by apply: (le_trans hM); rewrite lerDl ler01.
move=> x y hx hy; apply: (le_trans (hMb x y hx hy)).
by rewrite ler_wpM2r ?mdist_ge0 // lerDl ler01.
Qed.

(** Source for [allard_rectifiable_measure_rectifiable]: blueprint
    new:rectifiable_equiv, first implication: a set (H^k,k) rectifiable in
    the sense of Allard 2.8(4), p. 428, is (H^k,k) rectifiable in the sense
    of Federer 3.2.14, p. 252. The union of the images of the F_i is
    countably k rectifiable by [allard_section_image_countably_rectifiable]
    and contains H^k almost all of E. Direct formalisation. *)
Theorem allard_rectifiable_measure_rectifiable (E : set RnM) :
  is_allard_rectifiable E -> is_measure_m_rectifiable HK k E.
Proof.
move=> [hE [T [F [hF hnull]]]].
split=> //; split; first exact: (@hausdorff_measure_is_measure R RnM k).
exists (\bigcup_(i in @setT nat) [set y | exists z, F i z = y]); split=> //.
apply: countably_rectifiable_countable_union=> [|i _].
  exact: card_lexx.
exact: allard_section_image_countably_rectifiable (hF i).
Qed.

(** Source for [allard_section_image]: Allard 2.8(4), p. 428: the image of
    the map F_i of a pair (T_i, F_i), packed as a dependent pair.
    Definition. *)
Definition allard_section_image (d : Sec) : set RnM :=
  [set y | exists z, projT2 d z = y].

(** Source for [allard_inclusion_section]: Allard 2.8(4), p. 428: for every
    T in G(n,k) the inclusion of im T into R^n is a section of class one
    with T(F(z)) = z, since T o T = T (Allard 2.3, p. 421). It serves as the
    default pair of the enumeration. Supporting lemma. *)
Lemma allard_inclusion_section (S : GA) :
  @allard_class_one_section S (fun z => subspace_val z).
Proof.
pose W := im S.
pose NW := inner_norm (@restricted_inner_productP R Rn
  (@euclidean_inner_product R n) hBn W).
pose hNW := inner_norm_real_norm (@restricted_inner_productP R Rn
  (@euclidean_inner_product R n) hBn W).
split.
- have hL : norm_bounded_linear NW Nn (hom_of_linear (subspace_inclusion W)).
    exists 1; split; first exact: ler01.
    by move=> h; rewrite hom_of_linearE mul1r /NW restricted_inner_normE.
  have h1 : norm_class hNW hNn setT (hom_of_linear (subspace_inclusion W)) 1.
    apply: norm_class_linear=> // x _.
    by exists 1; split=> //; exact: ltr01.
  have -> : (fun z : subspace_space W => subspace_val z) =
      hom_of_linear (subspace_inclusion W) :> (_ -> _).
    by apply: funext=> z; rewrite hom_of_linearE.
  exact: (norm_class_firstP hNW hNn setT _).1 h1.
- move=> z.
  have [x hx] := (projector_subspaceE S (subspace_val z)).1 (subspace_valP z).
  have [hSS _ _] := projection_grassmannP S.
  have h : (set_val S : Hom Rn Rn) ((set_val S : Hom Rn Rn) x) =
      (set_val S : Hom Rn Rn) x.
    by rewrite -hom_compE hSS.
  by rewrite -hx h.
Qed.

(** Source for [allard_graph_chart]: Federer 3.1.19, p. 231, as recorded in
    the orthogonal graph charts of the Federer library: for a set B, an open
    set T, the orthogonal projection p onto R^k with orthogonal adjoint j,
    and a map g of class one on p[T] with p o g the identity on p[T] and
    g o p the identity on B n T. Definition. *)
Record allard_graph_chart (B : set Rn) := AllardGraphChart {
  allard_chart_domain : set Rn;
  allard_chart_projection : {linear Rn -> Rk};
  allard_chart_adjoint : {linear Rk -> Rn};
  allard_chart_inverse : Rk -> Rn;
  allard_chart_orthogonal : is_orthogonal_map (@euclidean_inner_product R k)
    (@euclidean_inner_product R n) allard_chart_adjoint;
  allard_chart_adjointP : is_adjoint (@euclidean_inner_product R k)
    (@euclidean_inner_product R n) allard_chart_adjoint allard_chart_projection;
  allard_chart_class : norm_class hNk hNn
    (allard_chart_projection @` allard_chart_domain) allard_chart_inverse 1;
  allard_chart_image : allard_chart_projection @` (B `&` allard_chart_domain) =
    allard_chart_projection @` allard_chart_domain;
  allard_chart_left : forall u, (allard_chart_projection @` allard_chart_domain) u ->
    allard_chart_projection (allard_chart_inverse u) = u;
  allard_chart_right : forall x, B x -> allard_chart_domain x ->
    allard_chart_inverse (allard_chart_projection x) = x }.

(** Source for [allard_graph_chart_sections]: blueprint
    new:rectifiable_equiv, second half of the proof: the part of B in the
    domain of a graph chart is covered by the images of countably many pairs
    (T, F) as in Allard 2.8(4), p. 428. The pairs are the planes and
    sections of [class_one_section_family]. Direct formalisation. *)
Lemma allard_graph_chart_sections (B : set Rn) (c : allard_graph_chart B) :
  exists D : set Sec, countable D /\
    (forall d, D d -> @allard_class_one_section (projT1 d) (projT2 d)) /\
    (forall x, B x -> allard_chart_domain c x ->
      exists d, D d /\ allard_section_image d x).
Proof.
have [C [hCc [hlaws [_ hcov]]]] := @class_one_section_family R n k B
  (@allard_chart_domain B c) (@allard_chart_projection B c)
  (@allard_chart_adjoint B c) (@allard_chart_inverse B c)
  (@allard_chart_orthogonal B c) (@allard_chart_adjointP B c)
  (@allard_chart_class B c) (@allard_chart_image B c)
  (@allard_chart_left B c) (@allard_chart_right B c).
pose pk (q : set_type (is_admissible_graph_ball
    ((@allard_chart_projection B c) @` (@allard_chart_domain B c)))) : Sec :=
  existT (fun S : GA => subspace_space (im S) -> RnM)
  (graph_section_plane (allard_chart_orthogonal c) (allard_chart_adjointP c))
  (graph_selected_section (allard_chart_orthogonal c) (allard_chart_adjointP c)
    (allard_chart_inverse c) q).
exists (pk @` C); split; first exact: sub_countable (card_image_le _ _) hCc.
split.
- by move=> _ [q hq <-]; exact: hlaws q.
- move=> x hxB hxT; have [q [hq [z hz]]] := hcov x hxB hxT.
  by exists (pk q); split; [exists q | exists z].
Qed.

(** Source for [submanifold_allard_sections]: blueprint
    new:rectifiable_equiv, second half of the proof: a k dimensional
    submanifold B of class 1 of R^n is covered by the images of countably
    many pairs (T, F) as in Allard 2.8(4), p. 428. Every point of B has an
    orthogonal graph chart (Federer 3.1.19, p. 231); countably many open
    balls inside chart domains cover B (Lindelof, Federer 2.2.4, p. 62);
    [allard_graph_chart_sections] applies to each chart. Direct
    formalisation. *)
Lemma submanifold_allard_sections (B : set Rn) :
  @is_euclidean_submanifold R n k 1 B ->
  exists D : set Sec, countable D /\
    (forall d, D d -> @allard_class_one_section (projT1 d) (projT2 d)) /\
    B `<=` \bigcup_(d in D) allard_section_image d.
Proof.
move=> hB.
have hch : @has_orthogonal_graph_charts R n k 1 B.
  apply: (@open_parametrisations_orthogonal_graphs R n k 1 B (leqnn 1)).
  apply: (@convex_coordinates_open_parametrisations R n k 1 B (leqnn 1)).
  exact: (@submanifold_convex_coordinates R n k 1 B hB).
pose good : set (set RnM) :=
  [set O : set RnM | open O /\
    exists c : allard_graph_chart B, O `<=` (@allard_chart_domain B c : set RnM)].
have hgood : B `<=` \bigcup_(O in good) O.
  move=> b hb.
  have [T [p [j [g [hint [hj [ha [_ [himg [_ [hg [_ [hleft [hright _]]]]]]]]]]]]]] :=
    hch b hb.
  pose c := @AllardGraphChart B T p j g hj ha hg himg hleft
    (fun x hx hT => hright x (conj hx hT)).
  have [r [hr hball]] := hint.
  exists [set x : RnM | Nn (x - b) < r]; last by rewrite /= subrr inner_norm0.
  split.
  + rewrite openE=> x hx.
    apply/(@inner_real_norm_same_nbhs R Rn _ hBn x _).2.
    apply: (norm_domain_interior_neighbourhood hNn _ x).1.
    exact: (@norm_open_ball_domain_interior R Rn Nn hNn b r x hx).
  + exists c=> x hx.
    have <- : b + (x - b) = x by rewrite addrC subrK.
    exact: hball (x - b) hx.
have [base hbase] := @euclidean_countable_open_base R n.
have [G [hGg [hGc hGcov]]] :=
  countable_base_open_subcover hbase (fun O (hO : good O) => hO.1) hgood.
have hsec O : exists D : set Sec, countable D /\
    (forall d, D d -> @allard_class_one_section (projT1 d) (projT2 d)) /\
    (G O -> O `&` B `<=` \bigcup_(d in D) allard_section_image d).
  case: (pselect (G O))=> [hO|hO].
  - have [_ [c hc]] := hGg O hO.
    have [D [hDc [hDl hDcov]]] := allard_graph_chart_sections c.
    exists D; split=> //; split=> // _ x [hxO hxB].
    by have [d [hd hdx]] := hDcov x hxB (hc x hxO); exists d.
  - exists set0; split; first exact: countable0.
    by split=> // [d []|/hO].
pose Ds O := projT1 (cid (hsec O)).
have hDs O : countable (Ds O) /\
    (forall d, Ds O d -> @allard_class_one_section (projT1 d) (projT2 d)) /\
    (G O -> O `&` B `<=` \bigcup_(d in Ds O) allard_section_image d).
  exact: (projT2 (cid (hsec O))).
exists (\bigcup_(O in G) Ds O); split.
  by apply: bigcup_countable hGc _ => O _; exact: (hDs O).1.
split.
- by move=> d [O _ hd]; exact: (hDs O).2.1 d hd.
- move=> x hx; have [O hO hxO] := hGcov x hx.
  have [d hd hdx] := (hDs O).2.2 hO x (conj hxO hx).
  by exists d=> //; exists O.
Qed.

(** Source for [measure_rectifiable_allard_rectifiable]: blueprint
    new:rectifiable_equiv, second implication: with k <= n (Allard 2.1,
    p. 420), a set (H^k,k) rectifiable in the sense of Federer 3.2.14,
    p. 252, is (H^k,k) rectifiable in the sense of Allard 2.8(4), p. 428.
    By Federer 3.2.29, p. 267, H^k almost all of E lies in countably many k
    dimensional submanifolds of class 1; [submanifold_allard_sections]
    covers each by countably many pairs (T_i, F_i); the inclusion of a
    member of G(n,k) completes the enumeration. Direct formalisation. *)
Theorem measure_rectifiable_allard_rectifiable (E : set RnM) :
  (k <= n)%N -> is_measure_m_rectifiable HK k E -> is_allard_rectifiable E.
Proof.
move=> hkn [hEc hEf]; split=> //.
have hHm : is_measure HK := @hausdorff_measure_is_measure R RnM k.
have [C [hCc hCs hCa]] := (@federer_3_2_29 R n k E).1 hEc.
have hsec B : exists D : set Sec, countable D /\
    (forall d, D d -> @allard_class_one_section (projT1 d) (projT2 d)) /\
    (C B -> B `<=` \bigcup_(d in D) allard_section_image d).
  case: (pselect (C B))=> [hB|hB].
  - have [D [hDc [hDl hDcov]]] := submanifold_allard_sections (hCs B hB).
    by exists D.
  - exists set0; split; first exact: countable0.
    by split=> // [d []|/hB].
pose Ds B := projT1 (cid (hsec B)).
have hDs B : countable (Ds B) /\
    (forall d, Ds B d -> @allard_class_one_section (projT1 d) (projT2 d)) /\
    (C B -> B `<=` \bigcup_(d in Ds B) allard_section_image d).
  exact: (projT2 (cid (hsec B))).
pose D := \bigcup_(B in C) Ds B.
have hDc : countable D.
  by apply: bigcup_countable hCc _ => B _; exact: (hDs B).1.
have [T0 _] := @projection_grassmann_point R n k hkn.
pose d0 : Sec := existT (fun S : GA => subspace_space (im S) -> RnM) T0
  (fun z => subspace_val z).
have [u [hu hsurj]] := @countable_default_enumeration {classic Sec} D d0 hDc.
exists (fun i => projT1 (u i)), (fun i => projT2 (u i)); split.
- move=> i; case: (hu i)=> [[B _ hd]|->].
  + exact: (hDs B).2.1 _ hd.
  + exact: allard_inclusion_section.
- apply: (measure_null_subset hHm _ hCa).
  move=> x [hxE hxn]; split=> // - [B hB hxB]; apply: hxn.
  have [d hd hdx] := (hDs B).2.2 hB x hxB.
  have hDd : D d by exists B.
  have [i hi] := hsurj d hDd.
  by exists i=> //; rewrite hi.
Qed.

(** Source for [new_rectifiable_equiv]: blueprint new:rectifiable_equiv:
    with k <= n (Allard 2.1, p. 420), a subset E of R^n is (H^k,k)
    rectifiable in the sense of Allard 2.8(4), p. 428, if and only if it
    is (H^k,k) rectifiable in the sense of Federer 3.2.14, p. 252. Direct
    formalisation. *)
Theorem new_rectifiable_equiv (E : set RnM) :
  (k <= n)%N -> is_allard_rectifiable E <-> is_measure_m_rectifiable HK k E.
Proof.
move=> hkn; split; first exact: allard_rectifiable_measure_rectifiable.
exact: measure_rectifiable_allard_rectifiable.
Qed.

(** Source for [measure_rectifiable_locally_rectifiable]: supporting
    al:2.8(4)(a)(b): if E is H^k measurable and (H^k,k) rectifiable in the
    sense of Federer 3.2.14, then E is locally rectifiable in the sense of
    AllardRectifiableVarifolds.v. For compact K, the countably rectifiable
    set containing H^k almost all of E also contains H^k almost all of
    E n K, and H^k(E n K) <= H^k(E) < oo. Supporting lemma. *)
Lemma measure_rectifiable_locally_rectifiable (E : set RnM) :
  measure_measurable HK E -> is_measure_m_rectifiable HK k E ->
  @is_locally_rectifiable_set R n k E.
Proof.
move=> hEm [[hHm [S [hSc hAE]]] hFinite].
split; first exact hEm.
move=> K hK.
have hEK : E `&` K `<=` E by move=> x [hxE _].
split; last exact: le_lt_trans (measure_mono hHm hEK) hFinite.
split; first exact hHm.
exists S; split=> //.
apply: (measure_null_subset hHm _ hAE).
by move=> x [[hxE _] hnS]; exact: conj hxE hnS.
Qed.

(** Source for [measure_rectifiable_density_characteristic]: Allard
    2.8(4)(a), p. 428, for E H^k measurable and (H^k,k) rectifiable in the
    sense of Federer 3.2.14: Θ^k(H^k⌞E, x) exists and equals 1 if x ∈ E and
    0 otherwise, for H^k almost all x ∈ U. Local rectifiability
    ([measure_rectifiable_locally_rectifiable]) and
    [locally_rectifiable_density_ae] give the assertion on R^n. Supporting
    lemma for [allard_2_8_4_a]. *)
Theorem measure_rectifiable_density_characteristic (U E : set RnM) :
  measure_measurable HK E -> is_measure_m_rectifiable HK k E ->
  HK (U `\` [set x | partial_function_graph
    (@metric_density R RnM k (measure_restrict HK E)) x
    (if `[< E x >] then 1%E else 0%E)]) = 0.
Proof.
move=> hEm hRect.
have hLoc := measure_rectifiable_locally_rectifiable hEm hRect.
have hHm : is_measure HK := @hausdorff_measure_is_measure R RnM k.
apply: (measure_null_subset hHm _ (@locally_rectifiable_density_ae R n k E hLoc)).
by move=> x [_ hn]; exact: hn.
Qed.

(** Source for [measure_rectifiable_tangent_ae]: Allard 2.8(4)(b), p. 428,
    for E as in [measure_rectifiable_density_characteristic]: Tan^k(H^k⌞E, x)
    belongs to G(n,k) for H^k almost all x ∈ E, by
    [set_approximate_tangent_plane_ae]. Supporting lemma for
    [allard_2_8_4_b]. *)
Theorem measure_rectifiable_tangent_ae (E : set RnM) :
  measure_measurable HK E -> is_measure_m_rectifiable HK k E ->
  measure_almost_everywhere_on HK E
    [set x | exists S, partial_function_graph
      (@approximate_tangent_plane R n k (measure_restrict HK E)) x S].
Proof.
move=> hEm hRect.
exact: @set_approximate_tangent_plane_ae R n k E
  (measure_rectifiable_locally_rectifiable hEm hRect).
Qed.

(** Source for [measure_rectifiable_tangent_measurable]: Allard 2.8(4)(b),
    p. 428, for E as in [measure_rectifiable_density_characteristic]: the
    map [x ↦ Tan^k(H^k⌞E, x)] is H^k⌞E measurable with values in G(n,k), by
    [set_tangent_plane_measurable]. Supporting lemma for [allard_2_8_4_b]. *)
Theorem measure_rectifiable_tangent_measurable (E : set RnM) :
  measure_measurable HK E -> is_measure_m_rectifiable HK k E ->
  is_measure_measurable_function (measure_restrict HK E)
    (@approximate_tangent_plane R n k (measure_restrict HK E)).
Proof.
move=> hEm hRect.
exact: @set_tangent_plane_measurable R n k E
  (measure_rectifiable_locally_rectifiable hEm hRect).
Qed.
(** Source for [allard_2_8_4_a]: Allard 2.8(4)(a), p. 428, with U = R^n:
    if E is H^k measurable and (H^k,k) rectifiable in Allard's sense, then
    Theta^k(H^k restricted to E, x) exists and equals the characteristic
    function of E at H^k almost all x. Allard derives it from Federer
    3.2.19, p. 256, and 2.8(2)(c); the proof passes to Federer's
    rectifiability by [allard_rectifiable_measure_rectifiable] and applies
    [measure_rectifiable_density_characteristic]. Direct formalisation. *)
Theorem allard_2_8_4_a (E : set RnM) :
  measure_measurable HK E -> is_allard_rectifiable E ->
  HK (~` [set x | partial_function_graph
    (@metric_density R RnM k (measure_restrict HK E)) x
    (if `[< E x >] then 1%E else 0%E)]) = 0%E.
Proof.
move=> hEm hE.
rewrite -setTD.
exact: measure_rectifiable_density_characteristic hEm
  (allard_rectifiable_measure_rectifiable hE).
Qed.

(** Source for [allard_2_8_4_b]: Allard 2.8(4)(b), p. 428, with U = R^n: if
    E is H^k measurable and (H^k,k) rectifiable in Allard's sense, then
    Tan^k(H^k restricted to E, x) belongs to G(n,k) for H^k almost all x in
    E, and [x -> Tan^k(H^k restricted to E, x)] is H^k restricted to E
    measurable. Allard derives it from Federer 3.2.25, p. 261; the proof
    passes to Federer's rectifiability and applies
    [measure_rectifiable_tangent_ae] and
    [measure_rectifiable_tangent_measurable]. Direct formalisation. *)
Theorem allard_2_8_4_b (E : set RnM) :
  measure_measurable HK E -> is_allard_rectifiable E ->
  measure_almost_everywhere_on HK E
    [set x | exists S, partial_function_graph
      (@approximate_tangent_plane R n k (measure_restrict HK E)) x S] /\
  is_measure_measurable_function (measure_restrict HK E)
    (@approximate_tangent_plane R n k (measure_restrict HK E)).
Proof.
move=> hEm hE; have hF := allard_rectifiable_measure_rectifiable hE.
split; first exact: measure_rectifiable_tangent_ae hEm hF.
exact: measure_rectifiable_tangent_measurable hEm hF.
Qed.
End Rectifiability.
