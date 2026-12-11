(** Federer (1969), 4.2.3, pp. 399–400, second proposition:
    the class of X in F_m(R^m) with M(X)<oo and
    spt(boundary X) in Bdry W, and the map
    X |-> (boundary X) restricted B, B={x: x_1=b_1}, used in
    Federer's induction. Here B is replaced by the closed
    half-space {x: x_1>=b_1}, whose intersection with
    spt(boundary X) is the same (spt(boundary X) lies in Clos W).
    Proved: the support of (boundary X) restricted B lies in
    B and Clos W; the support of (boundary X) restricted to the
    complementary half-space lies in the other faces of Clos W;
    the map is linear (4.2.1 restrictions of normal currents)
    and injective on the class (by the homotopy step); the
    class is a real vector space. The induction itself is in
    FlatBoxRigidityBox.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  cardinality classical_sets reals constructive_ereal ereal topology
  num_normedtype lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormOpenTopology NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness InnerMetric GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity IsotropyGroupTopology CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentBoundarySquared
  SmoothCompactSet FlatCurrentsUP FlatCurrentUnion CurrentLocallyFlatBoundary
  NormalCurrentsUP CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassRepresentation CurrentFiniteMassLinearBound
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentSliceFlatLength CurrentMassRepresentation
  CurrentRadonSupport CurrentRestrictionAlmostSets CurrentSupportLinearUnion
  CurrentLipschitzCompactImage DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  EuclideanOpenCoordinateBoxUP ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry TopologicalBorel FlatBoxRigidityRetraction
  FlatBoxRigidityBoundaryMass FlatBoxRigidityHomotopy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxSupportTrace.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Variable A : set UT.
Hypothesis hA : measure_measurable mu A.

(** Source for [flat_box_restriction_support_trace]: spt(T
    restricted A) lies in every closed D containing
    A and spt T, supporting the inclusions
    spt d(dX restricted B) in B and Clos[(Bdry W) minus B],
    Federer 4.2.3, p. 400, and spt d[T restricted L_j(W)]
    in L_j(Bdry W), p. 400. *)
Lemma flat_box_restriction_support_trace (D : set X) :
  @closed XT D -> @closed XT (@current_support R h2 n U hU m T) ->
  (forall z : UT, A z -> @current_support R h2 n U hU m T (set_val z) ->
    D (set_val z)) ->
  @current_support R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT A hA) `<=` D.
Proof.
move=> hD hS hAD.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm := distribution_representation_measure hBase.
pose S := [set z : UT | @current_support R h2 n U hU m T (set_val z)].
have hSClosed : closed S.
  exact: (@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT U) _ hS.
have hSm : measure_measurable mu S.
  have hB := closed_borel_set hSClosed.
  exact: (@current_slice_borel_set_measurable R h2 n U hU m T hT S hB).
have hAS := measure_measurable_intersection hm hA hSm.
have hEq := @current_measurable_restriction_almost_sets R h2 n m U hU T hT
  A (A `&` S) hA hAS.
rewrite hEq.
  apply: (@flat_box_restriction_support_closed R h2 n m U hU T hT _ hAS D hD).
  by move=> z [hAz hSz]; exact: hAD.
apply: (measure_null_subset hm _
  (@current_radon_outside_support_null R h2 n m U hU T hT)).
move=> z /= hNot hSz; apply: hNot; split=> [hAz|[] //].
by split.
Qed.
End FlatBoxSupportTrace.

(** Source for [flat_box_rigidity_space]: the hypotheses
    X in F_m(R^m), M(X)<oo and spt(boundary X) in Bdry W of the
    second proposition of Federer 4.2.3, p. 399. *)
Definition flat_box_rigidity_space (R : realType) (h2 : (1+1:R)!=0) k
    (W : set (R_n R k.+1))
    (X : @current_space R h2 k.+1 (fun _ => True)
      (fun x _ => @norm_full_domain_interior R (R_n R k.+1)
        (inner_norm (@euclidean_inner_productP R k.+1)) x) k.+1) : Prop :=
  @is_flat_current R h2 k.+1 k.+1 _ _ X /\
  (@CurrentMass.value R h2 k.+1 k.+1 _ _ X < +oo)%E /\
  @current_support R h2 k.+1 _ _ k
    (@current_boundary R h2 k.+1 k _ _ X) `<=`
    @closure (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W `\` W.

Section FlatBoxNormalBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).

(** Source for [flat_box_boundary_normal]: if X is flat and
    M(boundary X)<oo then boundary X is normal (its boundary is
    0), Federer 4.1.7, p. 358, as used for the restrictions
    in 4.2.3, p. 400. *)
Lemma flat_box_boundary_normal j
    (T : @current_space R h2 n FullX hFullX j.+1) :
  @is_flat_current R h2 n j.+1 FullX hFullX T ->
  (@CurrentMass.value R h2 n j FullX hFullX
    (@current_boundary R h2 n j FullX hFullX T) < +oo)%E ->
  @is_normal_current R h2 n FullX hFullX j
    (@current_boundary R h2 n j FullX hFullX T).
Proof.
move=> hFlat hMass; split; last first.
  have [K hK] := flat_current_boundary hFlat.
  exact: (@flat_supported_current_compact R h2 n j FullX hFullX K _ hK).
split; first exact: current_finite_mass_representation hMass.
case: j T hFlat hMass=> [|j] T hFlat hMass //=.
rewrite current_boundary_squared.
apply: current_finite_mass_representation.
by rewrite current_mass_zero.
Qed.
End FlatBoxNormalBoundary.

Section FlatBoxSpace.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R m FullX).
Local Notation C j := (@current_space R h2 m FullX hFullX j).
Local Notation spt j := (@current_support R h2 m FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 m j FullX hFullX).
Local Notation M j := (@CurrentMass.value R h2 m j FullX hFullX).
Local Notation Flat j := (@is_flat_current R h2 m j FullX hFullX).
Local Notation Rep j := (@is_integration_representable_current R h2 m j
  FullX hFullX).
Variables a b : X.
Variable W : set X.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Local Notation V := (@flat_box_rigidity_space R h2 k W).

(** Source for [flat_box_level]: u(x)=b_1-x_1, whose closed
    sublevel set {u<=0} is the half-space {x: x_1>=b_1} that
    replaces B={x: x_1=b_1}, Federer 4.2.3, p. 399. *)
Definition flat_box_level (x : X) : R := b ord0 - x ord0.

Let hLevelBound : @is_metric_lipschitz_bound R XT (real_line_metric R) setT
  flat_box_level 1.
Proof.
split=> [|x y _ _]; first exact: ler01.
rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
have -> : flat_box_level x - flat_box_level y = - (x - y) ord0.
  by rewrite /flat_box_level !ffunE opprB addrC addrA subrK opprB.
rewrite normrN; exact: box_boundary_coordinate_le_norm.
Qed.

Let hLevel : continuous (flat_box_level : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local (metric_lipschitz_of_bound hLevelBound)).

(** Source for [flat_box_face_restriction]: (boundary X)
    restricted B, Federer 4.2.3, p. 399, with B replaced by the
    closed half-space {x: x_1>=b_1}. *)
Definition flat_box_face_restriction (X0 : C m) (hR : Rep k (bd k X0)) : C k :=
  @current_measurable_restriction R h2 m k FullX hFullX (bd k X0) hR
    (@current_slice_closed_sublevel R m FullX flat_box_level 0)
    (current_slice_closed_sublevel_measurable hLevel hR 0).

(** Source for [flat_box_other_restriction]: (boundary X)
    restricted to the complementary open half-space
    {x: x_1<b_1}, Federer 4.2.3, p. 400. *)
Definition flat_box_other_restriction (X0 : C m) (hR : Rep k (bd k X0)) :
    C k :=
  @current_measurable_restriction R h2 m k FullX hFullX (bd k X0) hR
    (@current_slice_strict_superlevel R m FullX flat_box_level 0)
    (current_slice_strict_superlevel_measurable hLevel hR 0).

(** Source for [flat_box_face_decomposition]: boundary X is the
    sum of its restrictions to the two half-spaces, Federer
    4.2.3, p. 400. *)
Lemma flat_box_face_decomposition (X0 : C m) (hR : Rep k (bd k X0)) :
  bd k X0 = flat_box_face_restriction hR + flat_box_other_restriction hR.
Proof.
apply: current_measurable_restriction_complement_pair=> x.
rewrite /current_slice_closed_sublevel /current_slice_strict_superlevel /=.
by split=> [h|h]; [rewrite ltNge h | rewrite leNgt; apply/negP].
Qed.

Let hClosedBox : @closure XT W = closed_coordinate_box a b :=
  proper_coordinate_box_closure hW.

Let hab i : a i < b i := hW.1 i.

(** Source for [flat_box_rigidity_boundary_box]: points of
    Bdry W lie in the closed box and on one of its faces,
    Federer 4.2.3, p. 399. *)
Lemma flat_box_rigidity_boundary_box (x : X) :
  (@closure XT W `\` W) x ->
  (forall i, a i <= x i <= b i) /\ exists i, x i = a i \/ x i = b i.
Proof.
rewrite hClosedBox=> [[hC hNot]]; split; first exact: hC.
apply: contrapT=> hNone; apply: hNot; apply/(hW.2 x)=> i.
have /andP [hai hib] := hC i.
rewrite !lt_neqAle hai hib !andbT; apply/andP; split; apply/eqP=> hEq.
  by apply: hNone; exists i; left.
by apply: hNone; exists i; right.
Qed.

(** Source for [flat_box_coordinate_closed]: coordinate
    hyperplanes are closed, supporting the closed sets of
    Federer 4.2.3, p. 400. *)
Lemma flat_box_coordinate_closed i (c : R) : @closed XT [set x : X | x i = c].
Proof.
have hBound : @is_metric_lipschitz_bound R XT (real_line_metric R) setT
    (fun x : X => x i) 1.
  split=> [|x y _ _]; first exact: ler01.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  have -> : x i - y i = (x - y) i by rewrite !ffunE.
  exact: box_boundary_coordinate_le_norm.
have hCont : continuous ((fun x : X => x i) : XT -> real_line_metric R).
  exact: metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local (metric_lipschitz_of_bound hBound)).
exact: (@continuous_closedP XT (real_line_metric R) _).1 hCont _
  (@closed_eq R c).
Qed.

(** Source for [flat_box_other_faces_closed]: the union of the
    faces other than B is closed, Federer 4.2.3, p. 400. *)
Lemma flat_box_other_faces_closed :
  @closed XT (box_other_faces a b `&` @closure XT W).
Proof.
apply: closedI; last exact: closed_closure.
have -> : box_other_faces a b = [set x : X | x ord0 = a ord0] `|`
    \bigcup_(i in [set i : 'I_m | i != ord0])
      ([set x : X | x i = a i] `|` [set x | x i = b i]).
  apply/seteqP; split=> x [hx|hx].
  - by left.
  - by right; have [i [hi hxi]] := hx; exists i.
  - by left.
  - by right; have [i hi hxi] := hx; exists i.
apply: closedU; first exact: flat_box_coordinate_closed.
apply: closed_bigcup; first exact: finite_finset.
move=> i _; apply: closedU; exact: flat_box_coordinate_closed.
Qed.

Section Member.
Variable X0 : C m.
Hypothesis hX : V X0.
Let hBdFlat := flat_current_boundary hX.1.
Let hBdMass := flat_box_boundary_finite_mass hW hX.1 hX.2.1 hX.2.2.
Variable hR : Rep k (bd k X0).

Let hBdCompact : @compact XT (spt k (bd k X0)).
Proof.
have [K hK] := hBdFlat.
exact: (@flat_supported_current_compact R h2 m k FullX hFullX K _ hK).
Qed.

Let hBdClosed : @closed XT (spt k (bd k X0)) :=
  compact_closed (@metric_hausdorff R XT) hBdCompact.

(** Source for [flat_box_face_restriction_support]: spt
    [(boundary X) restricted B] lies in B and in Clos W, Federer
    4.2.3, p. 400. *)
Lemma flat_box_face_restriction_support :
  spt k (flat_box_face_restriction hR) `<=`
    [set x : X | x ord0 = b ord0] `&` @closure XT W.
Proof.
move=> x hx.
have hB := @current_measurable_restriction_support_subset R h2 m k FullX
  hFullX (bd k X0) hR _ _ x hx.
have [hBox _] := flat_box_rigidity_boundary_box (hX.2.2 x hB).
have hClosedLevel : @closed XT [set y : X | flat_box_level y <= 0].
  exact: (@continuous_closedP XT (real_line_metric R) _).1 hLevel _
    (@closed_le R 0).
have hLe := @flat_box_restriction_support_closed R h2 m k FullX hFullX
  (bd k X0) hR _ (current_slice_closed_sublevel_measurable hLevel hR 0) _
  hClosedLevel (fun z hz => hz) x hx.
split; last by rewrite hClosedBox.
have /andP [_ hxb] := hBox ord0.
by move: hLe; rewrite /flat_box_level /=; lra.
Qed.

(** Source for [flat_box_other_restriction_support]: spt of
    the restriction of boundary X to {x: x_1<b_1} lies in the
    other faces of Clos W, Federer 4.2.3, p. 400. *)
Lemma flat_box_other_restriction_support :
  spt k (flat_box_other_restriction hR) `<=`
    box_other_faces a b `&` @closure XT W.
Proof.
apply: flat_box_restriction_support_trace.
- exact: flat_box_other_faces_closed.
- exact: hBdClosed.
move=> z hz hS.
have hBd := hX.2.2 _ hS.
split; last exact: hBd.1.
have [hBox [i hi]] := flat_box_rigidity_boundary_box hBd.
move: hz; rewrite /current_slice_strict_superlevel /flat_box_level /= => hlt.
case: (eqVneq i ord0)=> [hi0|hi0].
  subst i; left; case: hi=> // hEq.
  by move: hlt; rewrite hEq subrr ltxx.
by right; exists i.
Qed.

(** Source for [flat_box_face_restriction_flat]: the restriction
    is flat with finite mass, Federer 4.2.3, p. 400 (4.1.17 and
    the first step). *)
Lemma flat_box_face_restriction_flat :
  Flat k (flat_box_face_restriction hR) /\
  (M k (flat_box_face_restriction hR) < +oo)%E.
Proof.
have [K hK] := hBdFlat.
split.
  exists K; exact: (@flat_summable_measurable_restriction_supported R h2 m k
    FullX hFullX K (bd k X0) hR hBdMass hK _ _).
rewrite /flat_box_face_restriction (current_measurable_restriction_mass).
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 m k FullX hFullX (bd k X0) hR).
have hm := distribution_representation_measure hBase.
apply: le_lt_trans (@measure_mono R UT _ hm _ setT (subsetT _)) _.
by rewrite -(@current_represented_mass_total R h2 m k FullX hFullX _ hR).
Qed.
End Member.

(** Source for [flat_box_face_restriction_injective]: if X is
    in the class and (boundary X) restricted B=0, then X=0,
    by X=h#([0,1] x [(boundary X) restricted B]), Federer 4.2.3,
    p. 399. *)
Theorem flat_box_face_restriction_injective (X0 : C m) (hX : V X0)
    (hR : Rep k (bd k X0)) :
  flat_box_face_restriction hR = 0 -> X0 = 0.
Proof.
move=> hZero.
apply: (box_face_homotopy_vanish (a := a) (b := b) hX.1)=> x hx.
rewrite (flat_box_face_decomposition hR) hZero add0r in hx.
exact: (flat_box_other_restriction_support hX hx).1.
Qed.

(** Source for [flat_box_rigidity_space_linear]: the class is a
    real vector space, as implicit in Federer 4.2.3, p. 399. *)
Lemma flat_box_rigidity_space_linear (c : R) (X0 Y0 : C m) :
  V X0 -> V Y0 -> V (c *: X0 + Y0).
Proof.
move=> [hXF [hXM hXS]] [hYF [hYM hYS]].
split; first exact: flat_current_linear_combination.
split.
  have [x [hx hXv]] := current_finite_mass_value hXM.
  have [y [hy hYv]] := current_finite_mass_value hYM.
  have hXle : (M m X0 <= x%:E)%E by rewrite hXv.
  have hYle : (M m Y0 <= y%:E)%E by rewrite hYv.
  have hb := @current_finite_mass_linear_bound R h2 m m FullX hFullX c X0 Y0
    x y hXle hYle.
  exact: le_lt_trans hb (ltry _).
rewrite linearP=> z /current_support_linear_union [hz|hz].
  exact: hXS.
exact: hYS.
Qed.
(** Source for [flat_box_boundary_representable]: boundary X is
    representable by integration for X in the class, by the
    first step of Federer 4.2.3, p. 399, and 4.1.7. *)
Lemma flat_box_boundary_representable (X0 : C m) : V X0 -> Rep k (bd k X0).
Proof.
move=> hX; apply: current_finite_mass_representation.
have hh := flat_box_boundary_finite_mass hW hX.1 hX.2.1 hX.2.2.
exact hh.
Qed.

(** Source for [flat_box_face_restriction_linear]: X |->
    (boundary X) restricted B is linear on the class, Federer
    4.2.3, p. 400, by the linearity of restrictions of normal
    currents (4.1.7, 4.2.1). *)
Lemma flat_box_face_restriction_linear (c : R) (X0 Y0 : C m)
    (hX : V X0) (hY : V Y0) (hRX : Rep k (bd k X0)) (hRY : Rep k (bd k Y0))
    (hRS : Rep k (bd k (c *: X0 + Y0))) :
  flat_box_face_restriction hRS =
    c *: flat_box_face_restriction hRX + flat_box_face_restriction hRY.
Proof.
have hEq : bd k (c *: X0 + Y0) = c *: bd k X0 + bd k Y0 by rewrite linearP.
have hRS' : Rep k (c *: bd k X0 + bd k Y0) by rewrite -hEq.
rewrite /flat_box_face_restriction (current_measurable_restriction_congruence
  _ (current_slice_closed_sublevel_measurable hLevel hRS' 0) hEq).
have hNX := flat_box_boundary_normal hX.1
  (flat_box_boundary_finite_mass hW hX.1 hX.2.1 hX.2.2).
have hNY := flat_box_boundary_normal hY.1
  (flat_box_boundary_finite_mass hW hY.1 hY.2.1 hY.2.2).
exact: (current_sublevel_restriction_normal_linear hLevel hNX hNY 0 hRX hRY
  hRS').
Qed.

(** Source for [flat_box_face_dependence]: if (boundary X)
    restricted B is r times (boundary Y) restricted B, then
    X=rY, by linearity and injectivity, Federer 4.2.3,
    pp. 399–400. *)
Theorem flat_box_face_dependence (r : R) (X0 Y0 : C m) (hX : V X0)
    (hY : V Y0) (hRX : Rep k (bd k X0)) (hRY : Rep k (bd k Y0)) :
  flat_box_face_restriction hRX = r *: flat_box_face_restriction hRY ->
  X0 = r *: Y0.
Proof.
move=> hXY.
have hD := flat_box_rigidity_space_linear (- r) hY hX.
have hRD := flat_box_boundary_representable hD.
have hZero : flat_box_face_restriction hRD = 0.
  by rewrite (flat_box_face_restriction_linear hY hX hRY hRX hRD) hXY
    scaleNr addNr.
have := flat_box_face_restriction_injective hD hZero.
by move/eqP; rewrite scaleNr addrC subr_eq0=> /eqP.
Qed.

End FlatBoxSpace.
