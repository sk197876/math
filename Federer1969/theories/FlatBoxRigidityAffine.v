(** Federer (1969), 4.2.3, p. 400, third proposition, the
    endpoint [federer_4_2_3_3]: if W is the open box of the
    second proposition, L_1,...,L_mu are univalent affine maps
    of R^m into R^n with L_j(W) n L_k(Clos W) empty whenever
    j<>k, T in F_m(R^n), M(T)<oo,
    spt T in U{L_j(Clos W): j=1,...,mu} and
    spt(boundary T) in U{L_j(Bdry W): j=1,...,mu}, then
    T=sum_j r_j L_j#([a_1,b_1] x ... x [a_m,b_m]) for some real
    numbers r_1,...,r_mu. Federer's proof is followed: T is the
    sum of the restrictions T restricted L_j(W) and of the
    restriction to the rest, which vanishes by the first
    proposition (its support lies in the H^m null set
    U{L_j(Bdry W)}); spt(boundary [T restricted L_j(W)]) lies in
    L_j(Bdry W); the second proposition and 4.1.15 give
    T restricted L_j(W)=r_j L_j#([a_1,b_1] x ... x [a_m,b_m]).
    The last step uses an affine left inverse g_j of L_j: by
    4.1.14 and 4.1.15, T restricted L_j(W)=L_j#(g_j#[T restricted
    L_j(W)]), and g_j#[T restricted L_j(W)] satisfies the
    hypotheses of the second proposition. The postscript (integer
    r_j when T is rectifiable, from 4.1.28) is
    [federer_4_2_3_3_integer] in FlatBoxRigidityAffineInteger.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  cardinality classical_sets reals constructive_ereal ereal topology
  num_normedtype lra.
From Federer Require Import Hom ModuleQuotient RealNormUP RealMetricBackground
  NormMetric NormOpenTopology NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormRegularityOperations NormClassOneUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness InnerMetric
  GrassmannSubspaces GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct AffineMaps AffineSubspaceSpace
  AffinePlaneLipschitzSection EuclideanLinearRangePlane EuclideanLinearMaps
  EuclideanAffineSmooth LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity MetricLocalLipschitzComposition
  IsotropyGroupTopology FunctionalSupportUP CurrentDomain CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentBoundarySquared
  CurrentSupportLinearUnion SmoothCompactSet FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary NormalCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableFinitePartition
  CurrentSlicesUP CurrentSliceFlatLength CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentFlatPushforwardZero CurrentNormalLipschitzMassBound
  EuclideanFundamentalCurrent EuclideanCharacteristicRestriction
  ClassOneDomainNullImage
  EuclideanHausdorffLebesgue HausdorffMeasure
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteUnionBound TopologicalBorel
  EuclideanLebesgueDimensions EuclideanOpenCoordinateBoxUP
  EuclideanOpenCoordinateBoxMeasure ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry FlatBoxRigidityNull FlatBoxRigidityBoundaryMass
  FlatBoxRigiditySpace
  FlatBoxRigidityBox FlatBoxRigidityProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxAffineAlgebra.
Variable R : realType.
Variables d n : nat.
Variable L : R_n R d -> R_n R n.
Hypothesis hL : is_affine_map L.
Hypothesis hInj : injective L.

(** Source for [flat_box_affine_range_plane]: the image of the
    univalent affine map L_j is a d dimensional affine subspace
    of R^n, Federer 4.2.3, p. 400, where the support of
    T restricted to the complement of U{L_j(W)} is placed in a
    finite family of affine subspaces (2.7.16, p. 133). *)
Lemma flat_box_affine_range_plane :
  @is_affine_subspace_dim R (R_n R n) d (L @` setT).
Proof.
pose D := @HomMap R (R_n R d) (R_n R n) (affine_linear_part L)
  (introT (asboolP _) (@affine_linear_part_linear R (R_n R d) (R_n R n) L hL)).
have hDInj : injective D.
  move=> x y hxy; apply: hInj.
  have hEqual := congr1 (fun z => z + L 0) hxy.
  change ((L x - L 0) + L 0 = (L y - L 0) + L 0) in hEqual.
  by rewrite !subrK in hEqual.
have [P hP] := @euclidean_injective_range_plane R d n D hDInj.
exists (L 0), P; apply/seteqP; split=> y.
- move=> [x _ <-]; change (grassmann_val P (L x - L 0)).
  have hx : range D (L x - L 0) by exists x.
  by move: hx; rewrite hP.
- move=> hy; change (grassmann_val P (y - L 0)) in hy.
  have : range D (y - L 0) by rewrite hP.
  case=> x _ hx; exists x=> //.
  change (L x - L 0 = y - L 0) in hx.
  by apply: (addIr (- L 0)).
Qed.

(** Source for [flat_box_affine_left_inverse]: a univalent
    affine L has an affine g with g(L(y))=y for y in R^d, as
    used through 4.1.15 for the conclusion
    T restricted L_j(W)=r_j L_j#([a_1,b_1] x ... x [a_m,b_m]),
    Federer 4.2.3, p. 400. *)
Lemma flat_box_affine_left_inverse :
  exists g : R_n R n -> R_n R d, is_affine_map g /\ forall y, g (L y) = y.
Proof.
have [f [g [hf [hg [hgf hRange]]]]] :=
  @affine_plane_lipschitz_section_exists R n d _ flat_box_affine_range_plane.
pose phi y := g (L y).
have hfphi y : f (phi y) = L y.
  have [x hx] := (hRange (L y)).2 (ex_intro2 _ _ y Logic.I erefl).
  by rewrite /phi -hx hgf.
have hPhiInj : injective phi.
  by move=> y z h; apply: hInj; rewrite -!hfphi h.
have hPhiAffine : is_affine_map phi.
  by move=> v w s t hst; rewrite /phi (hL _ _ hst) (hg _ _ _ _ hst).
pose D := @HomMap R (R_n R d) (R_n R d) (affine_linear_part phi)
  (introT (asboolP _)
    (@affine_linear_part_linear R (R_n R d) (R_n R d) phi hPhiAffine)).
have hDInj : injective (hom_as_linear D).
  move=> x y hxy; apply: hPhiInj.
  have hEqual := congr1 (fun z => z + phi 0) hxy.
  change ((phi x - phi 0) + phi 0 = (phi y - phi 0) + phi 0) in hEqual.
  by rewrite !subrK in hEqual.
have hOnto z : exists y, phi y = z.
  have [y hy] := @euclidean_injective_surjective R d _ hDInj (z - phi 0).
  exists y; change (phi y - phi 0 = z - phi 0) in hy.
  by apply: (addIr (- phi 0)).
have [psi hpsi] := choice hOnto.
exists (fun x => psi (g x)); split.
  move=> v w s t hst; apply: hPhiInj.
  rewrite hpsi (hPhiAffine _ _ _ _ hst) !hpsi.
  exact: hg.
by move=> y; apply: hPhiInj; rewrite hpsi.
Qed.
End FlatBoxAffineAlgebra.

Section FlatBoxSupportSum.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n FullX hFullX j).
Local Notation spt := (@current_support R h2 n FullX hFullX j).

(** Source for [flat_box_support_zero]: the zero current has
    empty support, Federer 4.1.7, p. 356, used for the support
    of the finite sum T=sum_j T restricted L_j(W), Federer
    4.2.3, p. 400. *)
Lemma flat_box_support_zero (x : X) : ~ spt 0 x.
Proof.
move=> [_ hNot]; apply: hNot; exists setT; split=> //; split.
  exact: openT.
move=> f _.
by rewrite (linear0 (@current_value R h2 n FullX hFullX j)) hom_zeroE.
Qed.

(** Source for [flat_box_support_sum]: the support of a finite
    sum lies in the union of the supports of its terms,
    Federer 4.1.7, p. 356, as used for
    spt boundary [T restricted L_j(W)], Federer 4.2.3, p. 400. *)
Lemma flat_box_support_sum (I : finType) (P : pred I) (F : I -> C) :
  spt (\sum_(i | P i) F i) `<=` [set x | exists i, P i /\ spt (F i) x].
Proof.
apply: (big_ind
  (fun S : C => spt S `<=` [set x | exists i, P i /\ spt (F i) x])).
- by move=> x /flat_box_support_zero.
- move=> S1 S2 h1 h2' x; rewrite -[S1]scale1r.
  by move=> /current_support_linear_union [hx|hx]; [exact: h1 | exact: h2'].
- by move=> i hi x hx; exists i.
Qed.
End FlatBoxSupportSum.

(** Source for [flat_box_affine_box_image]:
    L#([a_1,b_1] x ... x [a_m,b_m]) for an affine map L of R^m
    into R^n, Federer 4.2.3, p. 400 (4.1.14); the box current
    [a_1,b_1] x ... x [a_m,b_m] is E^m restricted W (4.1.8,
    p. 362), which is flat ([flat_box_product_space]). *)
Definition flat_box_affine_box_image (R : realType) (h2 : (1+1:R)!=0) k n
    (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (f : R_n R k.+1 -> R_n R n) (hf : is_affine_map f) :
    @current_space R h2 n (fun _ => True)
      (fun x _ => @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) k.+1 :=
  @CurrentFlatLipschitzPushforward.value R h2 k.+1 n k.+1
    (fun _ => True) (fun _ => True)
    (fun y _ => @norm_full_domain_interior R (R_n R k.+1)
      (inner_norm (@euclidean_inner_productP R k.+1)) y)
    (fun x _ => @norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x)
    f (fun _ _ => Logic.I) (@flat_box_affine_local R k.+1 n f hf)
    (@euclidean_fundamental_restricted_current R h2 k.+1 W hWm)
    (proj1 (@flat_box_product_space R h2 k a b W hW hWm)).

Section FlatBoxAffinePiece.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable (@euclidean_lebesgue_measure R m) W.
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Let hQFlat := proj1 (@flat_box_product_space R h2 k a b W hW hWm).
Variable L : Y -> X.
Hypothesis hL : is_affine_map L.
Hypothesis hInj : injective L.
Let hLLocal := @flat_box_affine_local R m n L hL.
Let hLImage (y : Y) (_ : FullY y) : FullX (L y) := Logic.I.

(** Source for [flat_box_affine_piece]: if S in F_m(R^n),
    M(S)<oo, spt S lies in L(Clos W) and spt(boundary S) lies
    in L(Bdry W), then S=r L#([a_1,b_1] x ... x [a_m,b_m]),
    Federer 4.2.3, p. 400, "hence infer from the preceding
    proposition and 4.1.15". *)
Lemma flat_box_affine_piece (S : C m)
    (hSF : @is_flat_current R h2 n m FullX hFullX S)
    (hSM : (@CurrentMass.value R h2 n m FullX hFullX S < +oo)%E) :
  spt m S `<=` L @` @closure YT W ->
  spt k (bd k S) `<=` L @` (@closure YT W `\` W) ->
  exists r : R, S = r *: flat_box_affine_box_image h2 hW hWm hL.
Proof.
move=> hSupp hBd.
have [g [hg hgL]] := flat_box_affine_left_inverse hL hInj.
have hgLocal := @flat_box_affine_local R n m g hg.
pose hGImage (x : X) (_ : FullX x) : FullY (g x) := Logic.I.
pose hIdImage (x : X) (_ : FullX x) : FullX x := Logic.I.
have hIdLocal := @flat_box_affine_local R n n (fun x => x)
  (linear_affine_map idfun).
pose Xj := @CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY
  hFullX hFullY g hGImage hgLocal S hSF.
have hLaws := @CurrentFlatLipschitzPushforward.laws R h2 n m m FullX FullY
  hFullX hFullY g hGImage hgLocal S hSF.
have hXjM : (@CurrentMass.value R h2 m m FullY hFullY Xj < +oo)%E.
  have [K hK] := hSF.
  exact: (@current_flat_lipschitz_image_finite_mass R h2 n m m FullX FullY
    hFullX hFullY g hGImage hgLocal K S _ hK hSM (hLaws.2 K hK)).
have hBdS := flat_current_boundary hSF.
have hXjBd : @current_support R h2 m FullY hFullY k
    (@current_boundary R h2 m k FullY hFullY Xj) `<=`
    @closure YT W `\` W.
  rewrite /Xj (@current_flat_lipschitz_pushforward_boundary R h2 n m k
    FullX FullY hFullX hFullY g hGImage hgLocal S hSF hBdS).
  move=> y hy.
  have [x hx <-] := @current_flat_lipschitz_pushforward_support R h2 n m k
    FullX FullY hFullX hFullY g hGImage hgLocal _ hBdS y hy.
  have [z hz <-] := hBd x hx.
  by rewrite hgL.
have [r hr] := @federer_4_2_3_2 R h2 k a b W hW hWm Xj hLaws.1 hXjM hXjBd.
exists r.
pose hLgLocal := @metric_local_lipschitz_composition R XT YT XT FullX FullY
  g L hGImage hgLocal hLLocal.
have hIdentity := @current_flat_lipschitz_identity_pushforward R h2 n m
  FullX hFullX hIdImage hIdLocal S hSF.
have hComp := @current_flat_lipschitz_pushforward_composition R h2 n m n m
  FullX FullY FullX hFullX hFullY hFullX g L hGImage hLImage hgLocal hLLocal
  S hSF.
have hAgree := @current_flat_lipschitz_support_agreement R h2 n n m
  FullX FullX hFullX hFullX (fun x => x) (fun x => L (g x)) hIdImage
  (fun x hx => @hLImage (g x) (hGImage x hx)) hIdLocal hLgLocal S hSF.
rewrite -hIdentity hAgree; last first.
  by move=> x hx; have [y _ <-] := hSupp x hx; rewrite hgL.
rewrite hComp.
pose hComb := flat_current_linear_combination r hQFlat
  (@flat_current_zero R h2 m m FullY hFullY).
rewrite (current_flat_lipschitz_pushforward_congruence _ _ _ _ hComb
  (_ : Xj = r *: Q + 0)); last by rewrite hr addr0.
rewrite current_flat_lipschitz_pushforward_linear.
by rewrite current_flat_lipschitz_pushforward_zero addr0.
Qed.
End FlatBoxAffinePiece.

Section FlatBoxAffineMain.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n q : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation UT := (current_domain R n FullX).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable (@euclidean_lebesgue_measure R m) W.
Variable L : 'I_q -> Y -> X.
Hypothesis hL : forall j, is_affine_map (L j).
Hypothesis hInj : forall j, injective (L j).
Local Notation ClW := (@closure YT W).
Hypothesis hDisj : forall j i, j != i -> L j @` W `&` L i @` ClW = set0.
Variable T : C m.
Hypothesis hFlat : @is_flat_current R h2 n m FullX hFullX T.
Hypothesis hMass : (@CurrentMass.value R h2 n m FullX hFullX T < +oo)%E.
Hypothesis hSupp : spt m T `<=` \bigcup_j L j @` ClW.
Hypothesis hBd : spt k (bd k T) `<=` \bigcup_j L j @` (ClW `\` W).

Let hT := @current_finite_mass_representation R h2 n m FullX hFullX T hMass.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m FullX hFullX T hT).
Let hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m FullX hFullX T hT)).
Local Notation restr A hA :=
  (@current_measurable_restriction R h2 n m FullX hFullX T hT A hA).

Let hOpen : @open YT W := flat_box_open hW.

Let hClCompact : @compact YT ClW.
Proof.
rewrite (proper_coordinate_box_closure hW).
exact: closed_coordinate_box_norm_compact.
Qed.

Let hBdCompact : @compact YT (ClW `\` W).
Proof.
apply: (subclosed_compact _ hClCompact); last by move=> y [].
rewrite setDE; apply: closedI; first exact: closed_closure.
exact: open_closedC.
Qed.

Let hLCont j : continuous (L j : YT -> XT) :=
  metric_local_lipschitz_continuous_whole
    (@flat_box_affine_local R m n (L j) (@hL j)).

Let hImageClosed j (A : set Y) : @compact YT A -> @closed XT (L j @` A).
Proof.
move=> hA; apply: (compact_closed (@metric_hausdorff R XT)).
have h := @continuous_compact YT XT (L j) A
  (continuous_subspaceT (@hLCont j)) hA.
exact h.
Qed.

Let pre (D : set X) : set UT := [set z : UT | D (set_val z)].

Let hPreBorel (D : set X) : @closed XT D -> borel_set (pre D).
Proof.
move=> hD; apply: closed_borel_set.
exact: (@continuous_closedP UT XT set_val).1
  (@set_type_val_continuous XT FullX) _ hD.
Qed.

Let hLsetBorel j : borel_set (pre (L j @` W)).
Proof.
have -> : pre (L j @` W) = pre (L j @` ClW) `\` pre (L j @` (ClW `\` W)).
  apply/seteqP; split=> z /=.
  - move=> [y hy hyz]; split; first by exists y=> //; exact: subset_closure.
    move=> [y' [_ hy'] hy'z]; apply: hy'.
    by have -> : y' = y by apply: (@hInj j); rewrite hy'z hyz.
  - move=> [[y hy hyz] hNot]; exists y=> //.
    by apply: contrapT=> hyW; apply: hNot; exists y.
apply: borel_set_difference; apply: hPreBorel; exact: hImageClosed.
Qed.

Let hBorelMeasurable (A : set UT) : borel_set A -> measure_measurable mu A :=
  @current_slice_borel_set_measurable R h2 n FullX hFullX m T hT A.

Let Rest : set UT := [set z | ~ exists j, (L j @` W) (set_val z)].

Let hRestBorel : borel_set Rest.
Proof.
have -> : Rest = ~` \bigcup_j pre (L j @` W).
  apply/seteqP; split=> z hz.
  - by move=> [j _ hj]; apply: hz; exists j.
  - by move=> [j hj]; apply: hz; exists j.
apply: borel_set_complement; apply: borel_set_countable_union.
  exact: finite_set_countable finite_finset.
by move=> j _; exact: hLsetBorel.
Qed.

Let A (i : 'I_q.+1) : set UT :=
  if unlift ord0 i is Some j then pre (L j @` W) else Rest.

Let hA i : measure_measurable mu (A i).
Proof.
rewrite /A; case: (unlift ord0 i)=> [j|]; apply: hBorelMeasurable.
  exact: hLsetBorel.
exact: hRestBorel.
Qed.

Local Notation S i := (restr (A i) (@hA i)).

(** Source for [flat_box_affine_decomposition]: T is the sum of
    T restricted L_j(W) and of T restricted to the complement
    of U{L_j(W): j=1,...,mu}, Federer 4.2.3, p. 400. *)
Lemma flat_box_affine_decomposition : T = \sum_i S i.
Proof.
apply: current_measurable_finite_partition.
apply: (@measure_almost_everywhere_mono R UT mu hm setT _ _
  (measure_almost_everywhere_true hm))=> z _.
case: (pselect (exists j, (L j @` W) (set_val z)))=> [[j hj]|hNone].
  exists (lift ord0 j); split; first by rewrite /A liftK.
  move=> i'; case: (unliftP ord0 i')=> [j' ->|->]; rewrite /A.
    rewrite liftK=> hj'; case: (eqVneq j' j)=> [-> //|hne].
    have hE := hDisj hne.
    have : (L j' @` W `&` L j @` ClW) (set_val z).
      split=> //; have [y hy <-] := hj; exists y=> //; exact: subset_closure.
    by rewrite hE.
  by rewrite unlift_none=> hRest; exfalso; apply: hRest; exists j.
exists ord0; split; first by rewrite /A unlift_none.
move=> i'; case: (unliftP ord0 i')=> [j' ->|->] //; rewrite /A liftK.
by move=> hj'; exfalso; apply: hNone; exists j'.
Qed.

(** Source for [flat_box_affine_restriction_flat]: every
    restriction T restricted A is flat with finite mass, Federer
    4.2.3, p. 400 (4.1.17). *)
Lemma flat_box_affine_restriction_flat (B : set UT)
    (hB : measure_measurable mu B) :
  @is_flat_current R h2 n m FullX hFullX (restr B hB) /\
  (@CurrentMass.value R h2 n m FullX hFullX (restr B hB) < +oo)%E.
Proof.
have [K hK] := hFlat.
split.
  exists K; exact: (@flat_summable_measurable_restriction_supported R h2 n m
    FullX hFullX K T hT hMass hK B hB).
rewrite current_measurable_restriction_mass.
apply: le_lt_trans (@measure_mono R UT _ hm _ setT (subsetT _)) _.
by rewrite -(@current_represented_mass_total R h2 n m FullX hFullX _ hT).
Qed.

Let hTClosed : @closed XT (spt m T).
Proof.
have [K hK] := hFlat.
apply: (compact_closed (@metric_hausdorff R XT)).
exact: (@flat_supported_current_compact R h2 n m FullX hFullX K _ hK).
Qed.

Let hBoundaryNull j : @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m
    (L j @` (ClW `\` W)) = 0%E.
Proof.
have hOne := (@norm_class_firstP R Y X NY NX hNY hNX FullY (L j)).1
  (@euclidean_affine_map_smooth R m n FullY hFullY (L j) (@hL j) 1%N).
apply: (@class_one_domain_hausdorff_null_image R m n m FullY (ClW `\` W)
  (L j) hOne (fun _ _ => Logic.I)).
rewrite (euclidean_hausdorff_spherical_lebesgue _).1.
rewrite (proper_coordinate_box_closure hW).
exact: proper_coordinate_box_null_boundary hW.
Qed.

(** Source for [flat_box_affine_rest_zero]: T restricted to the
    complement of U{L_j(W): j=1,...,mu} is zero, because its
    support lies in U{L_j(Bdry W)}, an H^m null subset of a
    finite family of m dimensional affine subspaces, Federer
    4.2.3, p. 400 (first proposition). *)
Lemma flat_box_affine_rest_zero : S ord0 = 0.
Proof.
have [hF hM] := flat_box_affine_restriction_flat (@hA ord0).
have hSpt : spt m (S ord0) `<=` \bigcup_j L j @` (ClW `\` W).
  apply: flat_box_restriction_support_trace=> //.
    apply: closed_bigcup; first exact: finite_finset.
    by move=> j _; exact: hImageClosed.
  move=> z; rewrite /A unlift_none=> hz hzT.
  have [j _ [y hy hyz]] := hSupp hzT.
  exists j=> //; exists y=> //; split=> // hyW.
  by apply: hz; exists j; exists y.
apply: (@federer_4_2_3_1 R h2 n m q (fun j => L j @` setT)
  (fun j => flat_box_affine_range_plane (@hL j) (@hInj j)) _ hF hM).
  have hH := @hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m.
  apply/eqP; rewrite eq_le (measure_nonnegative hH) andbT.
  apply: le_trans (measure_mono hH hSpt) _.
  apply: le_trans (measure_finite_union_bound _ hH) _.
  by rewrite big1 ?lexx // => j _; rewrite hBoundaryNull.
move=> x hx.
have [j _ [y _ hyx]] := hSupp (@current_measurable_restriction_support_subset
  R h2 n m FullX hFullX T hT _ _ x hx).
by exists j=> //; exists y.
Qed.

Local Notation Sj j := (S (lift ord0 j)).

(** Source for [flat_box_affine_piece_support]:
    spt[T restricted L_j(W)] lies in L_j(Clos W), Federer 4.2.3,
    p. 400. *)
Lemma flat_box_affine_piece_support j : spt m (Sj j) `<=` L j @` ClW.
Proof.
apply: (@flat_box_restriction_support_closed R h2 n m FullX hFullX T hT _
  (@hA (lift ord0 j)) _ (@hImageClosed j _ hClCompact)).
move=> z; rewrite /A liftK=> [[y hy hyz]].
by exists y=> //; exact: subset_closure.
Qed.

Lemma flat_box_affine_sum : T = \sum_j Sj j.
Proof.
have h := flat_box_affine_decomposition.
by rewrite big_ord_recl flat_box_affine_rest_zero add0r in h.
Qed.

(** Source for [flat_box_affine_piece_boundary]:
    spt boundary[T restricted L_j(W)] lies in
    L_j(Clos W) n [(spt boundary T) u U{L_k(Clos W): k<>j}],
    hence in L_j(Bdry W), Federer 4.2.3, p. 400. *)
Lemma flat_box_affine_piece_boundary j :
  spt k (bd k (Sj j)) `<=` L j @` (ClW `\` W).
Proof.
move=> x hx.
have hxS := @current_boundary_support_subset R h2 n k FullX hFullX _ x hx.
have [y hy hyx] := flat_box_affine_piece_support hxS.
case: (pselect (W y))=> hyW; last by exists y.
have hOut i : i != j -> ~ (L i @` ClW) x.
  move=> hij hxC.
  have hji : j != i by rewrite eq_sym.
  have hE := hDisj hji.
  have : (L j @` W `&` L i @` ClW) x by split=> //; exists y.
  by rewrite hE.
have hDecomp : T = Sj j + \sum_(i | i != j) Sj i.
  by rewrite {1}flat_box_affine_sum (bigD1 j).
have hBdT := congr1 (bd k) hDecomp.
rewrite linearD in hBdT.
have hBdEq : bd k (Sj j) =
    (-1) *: bd k (\sum_(i | i != j) Sj i) + bd k T.
  by rewrite hBdT scaleN1r addrCA addNr addr0.
rewrite hBdEq in hx.
case: (current_support_linear_union hx)=> [hx1|hx2].
  have hxSum := @current_boundary_support_subset R h2 n k FullX hFullX _ x hx1.
  have [i [hij hxi]] := flat_box_support_sum hxSum.
  by exfalso; apply: (hOut i hij); exact: flat_box_affine_piece_support hxi.
have [i _ [y' hy' hy'x]] := hBd hx2.
case: (eqVneq i j)=> [hij|hij]; first by subst i; exists y'.
by exfalso; apply: (hOut i hij); exists y'=> //; exact: hy'.1.
Qed.

(** Source for [flat_box_affine_main]: the third proposition of
    Federer 4.2.3, p. 400. *)
Theorem flat_box_affine_main : exists r : 'I_q -> R,
  T = \sum_j r j *: flat_box_affine_box_image h2 hW hWm (@hL j).
Proof.
have hPieces j : exists r : R,
    Sj j = r *: flat_box_affine_box_image h2 hW hWm (@hL j).
  have [hF hM] := flat_box_affine_restriction_flat (@hA (lift ord0 j)).
  exact: (flat_box_affine_piece hW hWm (@hL j) (@hInj j) hF hM
    (@flat_box_affine_piece_support j) (@flat_box_affine_piece_boundary j)).
have [r hr] := choice hPieces.
exists r; rewrite {1}flat_box_affine_sum.
by apply: eq_bigr=> j _; exact: hr.
Qed.
End FlatBoxAffineMain.

(** Source for [federer_4_2_3_3]: Federer (1969), 4.2.3, p. 400,
    third proposition: suppose W is as above and L_1,...,L_mu
    are univalent affine maps of R^m into R^n such that
    L_j(W) n L_k(Clos W)=empty whenever j<>k. If T in F_m(R^n),
    M(T)<oo, spt T in U{L_j(Clos W): j=1,...,mu} and
    spt(boundary T) in U{L_j(Bdry W): j=1,...,mu}, then there
    exist real numbers r_1,...,r_mu such that
    T=sum_j r_j L_j#([a_1,b_1] x ... x [a_m,b_m]). Here m=k+1,
    mu=q, the indices run over 'I_q, Bdry W is Clos W minus W,
    and L_j#([a_1,b_1] x ... x [a_m,b_m]) is
    [flat_box_affine_box_image], the flat Lipschitz image
    (4.1.14) of E^m restricted W (4.1.8, p. 362). The postscript
    "if also T in R_m(R^n), then r_1,...,r_mu are integers"
    (from 4.1.28) is [federer_4_2_3_3_integer]. *)
Theorem federer_4_2_3_3 (R : realType) (h2 : (1+1:R)!=0) k n q
    (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (L : 'I_q -> R_n R k.+1 -> R_n R n)
    (hL : forall j, is_affine_map (L j))
    (hInj : forall j, injective (L j))
    (hDisj : forall j i, j != i ->
      L j @` W `&` L i @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W = set0)
    (T : @current_space R h2 n (fun _ => True)
      (fun x _ => @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) k.+1)
    (hFlat : @is_flat_current R h2 n k.+1 _ _ T)
    (hMass : (@CurrentMass.value R h2 n k.+1 _ _ T < +oo)%E)
    (hSupp : @current_support R h2 n _ _ k.+1 T `<=`
      \bigcup_j L j @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W)
    (hBd : @current_support R h2 n _ _ k
      (@current_boundary R h2 n k _ _ T) `<=`
      \bigcup_j L j @` (@closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W `\` W)) :
  exists r : 'I_q -> R,
    T = \sum_j r j *: flat_box_affine_box_image h2 hW hWm (hL j).
Proof.
exact: (flat_box_affine_main hW hWm hL hInj hDisj hFlat hMass hSupp hBd).
Qed.
