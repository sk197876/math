(** Federer (1969), 4.2.3, pp. 399–400, second proposition:
    if -oo<a_i<b_i<oo for i=1,...,m,
    W=R^m n {x: a_i<x_i<b_i for i=1,...,m}, X in F_m(R^m),
    M(X)<oo and spt(boundary X) lies in Bdry W, then
    X=r[a_1,b_1] x ... x [a_m,b_m] for some real r.
    Federer computes X=h#([0,1] x [(boundary X) restricted B])
    and, by induction on m, p#[(boundary X) restricted B]=
    r[a_2,b_2] x ... x [a_m,b_m]. The induction here proves the
    equivalent linear-algebra form: the class of such X is at
    most one dimensional. The map X |-> p#[(boundary X)
    restricted B] is linear and injective (FlatBoxRigiditySpace.v)
    with values in the class for Z in R^(m-1) (the support
    inclusions displayed on p. 400), and xi#p#=id recovers
    (boundary X) restricted B. For m=1 the point-support case
    gives (boundary X) restricted B=r[b_1]. The product
    [a_1,b_1] x ... x [a_m,b_m] is E^m restricted W by 4.1.8
    ([scalar_rectangle_euclidean_restriction]), which belongs to
    the class and is nonzero; this gives Federer's conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  cardinality classical_sets reals constructive_ereal ereal topology
  num_normedtype lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormOpenTopology NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormRegularityOperations NormClassOneUP NormLocalLipschitzScalarProduct
  InnerNorm HilbertFormCompactness InnerMetric GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct AffineMaps EuclideanAffineSmooth
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  MetricLocalLipschitzComposition IsotropyGroupTopology CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentBoundarySquared
  CurrentSupportNegate SmoothCompactSet FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary NormalCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatLipschitzComposition CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSupportAgreement CurrentFlatPushforwardZero
  CurrentNormalLipschitzMassBound CurrentCompactSmoothValue CurrentDirac
  CurrentFlatPointSupport EuclideanFundamentalCurrent
  EuclideanFundamentalCurrentVariation EuclideanFullDomainMeasure
  OpenSubspaceMeasure EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction CurrentCharacteristicSupportClosure
  EuclideanCharacteristicBoundaryNullComplement
  CurrentCharacteristicOpenNonzero CharacteristicCurrentNullBoundary
  CoordinateBoxIntegralCurrent PolyhedralCurrentFlat
  EuclideanCompactLebesgueData DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  EuclideanLebesgueDimensions EuclideanOpenCoordinateBoxUP
  EuclideanOpenCoordinateBoxMeasure ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry FlatBoxRigidityRetraction
  FlatBoxRigidityBoundaryMass FlatBoxRigidityHomotopy FlatBoxRigiditySpace.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxAffine.
Variable R : realType.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).

(** Source for [flat_box_affine_local]: affine maps between
    Euclidean spaces are locally Lipschitzian, as needed for
    p and xi=(p|B)^(-1) in Federer 4.2.3, p. 400. *)
Lemma flat_box_affine_local (f : X -> Y) : is_affine_map f ->
  @is_locally_metric_lipschitz R (real_norm_metric_space hNX)
    (real_norm_metric_space hNY) FullX f.
Proof.
move=> hf.
exact: (@norm_class_one_locally_metric_lipschitz R X Y NX NY hNX hNY FullX f
  ((@norm_class_firstP R X Y NX NY hNX hNY FullX f).1
    (@euclidean_affine_map_smooth R n nu FullX hFullX f hf 1%N))).
Qed.

(** Source for [flat_box_coordinate_continuous]: coordinates
    are continuous, supporting the closed and open sets of
    Federer 4.2.3, pp. 399–400. *)
Lemma flat_box_coordinate_continuous (i : 'I_n) :
  continuous ((fun x : X => x i) :
    real_norm_metric_space hNX -> real_line_metric R).
Proof.
have hBound : @is_metric_lipschitz_bound R (real_norm_metric_space hNX)
    (real_line_metric R) setT (fun x : X => x i) 1.
  split=> [|x y _ _]; first exact: ler01.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  have -> : x i - y i = (x - y) i by rewrite !ffunE.
  exact: box_boundary_coordinate_le_norm.
exact: metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local (metric_lipschitz_of_bound hBound)).
Qed.

(** Source for [flat_box_open]: the box W is open, Federer
    4.2.3, p. 399. *)
Lemma flat_box_open (a b : X) (W : set X) :
  @is_euclidean_open_coordinate_box R n a b W ->
  @open (real_norm_metric_space hNX) W.
Proof.
move=> hW.
have hC : @closed (real_norm_metric_space hNX) (~` W).
  have -> : ~` W = \bigcup_(i in [set: 'I_n])
      ([set x : X | x i <= a i] `|` [set x | b i <= x i]).
    apply/seteqP; split=> x.
      move=> hx; apply: contrapT=> hNone; apply: hx; apply/(hW.2 x)=> i.
      rewrite !ltNge; apply/andP; split; apply/negP=> h; apply: hNone;
        exists i=> //; [left|right]; exact: h.
    move=> [i _ hi] /(hW.2 x)/(_ i)/andP [h1 h2].
    by case: hi=> /= h; lra.
  apply: closed_bigcup; first exact: finite_finset.
  move=> i _; have hCont := @flat_box_coordinate_continuous i.
  have hCl := (@continuous_closedP (real_norm_metric_space hNX)
    (real_line_metric R) _).1 hCont.
  apply: closedU; [exact: hCl _ (@closed_le R (a i)) |
    exact: hCl _ (@closed_ge R (b i))].
by rewrite -[W]setCK; apply: closed_openC.
Qed.
End FlatBoxAffine.

Section FlatBoxPointMass.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C j := (@current_space R h2 1 FullX hFullX j).
Local Notation V W := (@flat_box_rigidity_space R h2 0 W).
Variables a b : X.
Variable W : set X.
Hypothesis hW : @is_euclidean_open_coordinate_box R 1 a b W.

(** Source for [flat_box_face_point]: for m=1, B={b_1} and
    (boundary X) restricted B=r[b_1], Federer 4.2.3, p. 399. *)
Lemma flat_box_face_point (X0 : C 1) (hX : V W X0)
    (hR : @is_integration_representable_current R h2 1 0 FullX hFullX
      (@current_boundary R h2 1 0 FullX hFullX X0)) :
  exists c : R, flat_box_face_restriction b hR =
    c *: @dirac_current R h2 1 FullX hFullX b.
Proof.
have [hFlat _] := flat_box_face_restriction_flat hW hX hR.
have hSupport : forall x, @current_support R h2 1 FullX hFullX 0
    (flat_box_face_restriction b hR) x -> x = b.
  move=> x hx; have [hx0 _] := flat_box_face_restriction_support hW hX hx.
  by apply/ffunP=> i; rewrite (ord1 i).
have [K hK] := hFlat.
have hCompact := @flat_supported_current_compact R h2 1 0 FullX hFullX K _ hK.
exists (@current_compact_total R h2 1 FullX hFullX _ hCompact).
exact: (@current_flat_zero_point_support R h2 1 FullX hFullX b Logic.I _
  hFlat hSupport hCompact).
Qed.

(** Source for [flat_box_rigidity_base]: the case m=1 of the
    second proposition in the dimension form, Federer 4.2.3,
    p. 399. *)
Theorem flat_box_rigidity_base (X0 Y0 : C 1) :
  V W X0 -> V W Y0 -> Y0 <> 0 -> exists r : R, X0 = r *: Y0.
Proof.
move=> hX hY hY0.
have hRX := flat_box_boundary_representable hW hX.
have hRY := flat_box_boundary_representable hW hY.
have [cX hcX] := flat_box_face_point hX hRX.
have [cY hcY] := flat_box_face_point hY hRY.
have hcY0 : cY != 0.
  apply/negP=> /eqP hc; apply: hY0.
  apply: (flat_box_face_restriction_injective (hR := hRY) hW hY).
  by rewrite hcY hc scale0r.
exists (cX / cY).
apply: (flat_box_face_dependence (hRX := hRX) (hRY := hRY) hW hX hY).
by rewrite hcX hcY scalerA divfK.
Qed.
End FlatBoxPointMass.

(** Source for [flat_box_projection]: p(x)=(x_2,...,x_m),
    Federer 4.2.3, p. 400. *)
Definition flat_box_projection (R : realType) j (x : R_n R j.+2) : R_n R j.+1 :=
  [ffun i => x (lift ord0 i)].

(** Source for [flat_box_section]: xi(y)=(c,y_1,...,y_(m-1)),
    the inverse of p restricted to {x: x_1=c}, Federer 4.2.3,
    p. 400, with c=b_1. *)
Definition flat_box_section (R : realType) j (c : R) (y : R_n R j.+1) :
    R_n R j.+2 :=
  [ffun i => if unlift ord0 i is Some i' then y i' else c].

Section FlatBoxStep.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation m := j.+2.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R j.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R j.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm
  (@euclidean_inner_productP R j.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation CX d := (@current_space R h2 m FullX hFullX d).
Local Notation CY d := (@current_space R h2 j.+1 FullY hFullY d).
Local Notation sptX d := (@current_support R h2 m FullX hFullX d).
Local Notation sptY d := (@current_support R h2 j.+1 FullY hFullY d).
Local Notation bdX d := (@current_boundary R h2 m d FullX hFullX).
Local Notation bdY d := (@current_boundary R h2 j.+1 d FullY hFullY).
Local Notation VX W := (@flat_box_rigidity_space R h2 j.+1 W).
Local Notation VY Z := (@flat_box_rigidity_space R h2 j Z).
Variables a b : X.
Variable W : set X.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.

Hypothesis IH : forall (a' b' : Y) (Z : set Y),
  @is_euclidean_open_coordinate_box R j.+1 a' b' Z ->
  forall X0 Y0 : CY j.+1, VY Z X0 -> VY Z Y0 -> Y0 <> 0 ->
  exists r : R, X0 = r *: Y0.

Local Notation p := (@flat_box_projection R j).
Local Notation xi := (@flat_box_section R j (b ord0)).

Let hab i : a i < b i := hW.1 i.

Let hPAffine : is_affine_map p.
Proof.
move=> v w s t _; apply/ffunP=> i; by rewrite !ffunE.
Qed.

Let hXiAffine : is_affine_map xi.
Proof.
move=> v w s t hst; apply/ffunP=> i; rewrite !ffunE.
by case: (unlift ord0 i)=> [i'|]; rewrite ?ffunE // -mulrDl hst mul1r.
Qed.

Let hPLocal := @flat_box_affine_local R m j.+1 p hPAffine.
Let hXiLocal := @flat_box_affine_local R j.+1 m xi hXiAffine.
Let hPImage (x : X) (_ : FullX x) : FullY (p x) := Logic.I.
Let hXiImage (y : Y) (_ : FullY y) : FullX (xi y) := Logic.I.
Let hIdImage (x : X) (_ : FullX x) : FullX x := Logic.I.
Let hIdLocal := @flat_box_affine_local R m m (fun x => x)
  (linear_affine_map idfun).

Local Notation pushP d := (@CurrentFlatLipschitzPushforward.value R h2 m j.+1 d
  FullX FullY hFullX hFullY p hPImage hPLocal).
Local Notation pushXi d := (@CurrentFlatLipschitzPushforward.value R h2 j.+1 m
  d FullY FullX hFullY hFullX xi hXiImage hXiLocal).

Let Z : set Y := [set y | forall i, p a i < y i < p b i].
Let hZ : @is_euclidean_open_coordinate_box R j.+1 (p a) (p b) Z.
Proof. by split=> // i; rewrite !ffunE; exact: hab. Qed.

(** Source for [flat_box_section_projection]: xi(p(x))=x for x
    in B={x: x_1=b_1}, Federer 4.2.3, p. 400. *)
Lemma flat_box_section_projection (x : X) : x ord0 = b ord0 -> xi (p x) = x.
Proof.
move=> hx; apply/ffunP=> i; rewrite !ffunE.
by case: unliftP=> [i' ->|->]; rewrite ?ffunE.
Qed.

(** Source for [flat_box_section_recover]: xi#(p#S)=S whenever
    spt S lies in B, Federer 4.2.3, p. 400 (4.1.14, 4.1.15). *)
Lemma flat_box_section_recover (S : CX j.+1)
    (hS : @is_flat_current R h2 m j.+1 FullX hFullX S) hQ :
  sptX j.+1 S `<=` [set x | x ord0 = b ord0] ->
  pushXi j.+1 (pushP j.+1 S hS) hQ = S.
Proof.
move=> hSB.
rewrite (current_flat_lipschitz_pushforward_proof_independent hFullX hXiImage
  hXiLocal hQ
  (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 m j.+1 j.+1 FullX FullY
    hFullX hFullY p hPImage hPLocal S hS))).
rewrite -(@current_flat_lipschitz_pushforward_composition R h2 m j.+1 m j.+1
  FullX FullY FullX hFullX hFullY hFullX p xi hPImage hXiImage hPLocal
  hXiLocal S hS).
rewrite (@current_flat_lipschitz_support_agreement R h2 m m j.+1 FullX FullX
  hFullX hFullX _ (fun x => x) _ hIdImage _ hIdLocal S hS).
  exact: current_flat_lipschitz_identity_pushforward.
move=> x hx; exact: flat_box_section_projection (hSB x hx).
Qed.

Section Member.
Variable X0 : CX m.
Hypothesis hX : VX W X0.
Variable hR : @is_integration_representable_current R h2 m j.+1 FullX hFullX
  (bdX j.+1 X0).
Let E0 := flat_box_face_restriction b hR.
Let hE0 := flat_box_face_restriction_flat hW hX hR.

(** Source for [flat_box_projected_face]: p#[(boundary X)
    restricted B], Federer 4.2.3, p. 400. *)
Definition flat_box_projected_face : CY j.+1 := pushP j.+1 E0 hE0.1.

(** Source for [flat_box_projected_face_space]: p#[(boundary X)
    restricted B] lies in F_(m-1)(R^(m-1)), has finite mass and
    spt(boundary p#[(boundary X) restricted B]) lies in Bdry Z,
    Federer 4.2.3, p. 400. *)
Lemma flat_box_projected_face_space : VY Z flat_box_projected_face.
Proof.
have hLaws := @CurrentFlatLipschitzPushforward.laws R h2 m j.+1 j.+1 FullX
  FullY hFullX hFullY p hPImage hPLocal E0 hE0.1.
split; first exact: hLaws.1.
split.
  have [K hK] := hE0.1.
  exact: (@current_flat_lipschitz_image_finite_mass R h2 m j.+1 j.+1 FullX
    FullY hFullX hFullY p hPImage hPLocal K E0 _ hK hE0.2 (hLaws.2 K hK)).
have hBdE0 := flat_current_boundary hE0.1.
rewrite /flat_box_projected_face (@current_flat_lipschitz_pushforward_boundary
  R h2 m j.+1 j FullX FullY hFullX hFullY p hPImage hPLocal E0 hE0.1 hBdE0).
move=> y hy.
have [x hx <-] := @current_flat_lipschitz_pushforward_support R h2 m j.+1 j
  FullX FullY hFullX hFullY p hPImage hPLocal _ hBdE0 y hy.
have hFace := flat_box_face_restriction_support hW hX
  (@current_boundary_support_subset R h2 m j FullX hFullX E0 x hx).
have hDecomp := flat_box_face_decomposition b hR.
have hOpp : bdX j E0 = - bdX j (flat_box_other_restriction b hR).
  apply/eqP; rewrite -addr_eq0 -linearD -hDecomp.
  apply/eqP; exact: current_boundary_squared.
have hOther : box_other_faces a b x.
  move: hx; rewrite hOpp current_support_negate=> hx.
  exact: (flat_box_other_restriction_support hW hX
    (@current_boundary_support_subset R h2 m j FullX hFullX _ x hx)).1.
have [hx0 hClos] := hFace.
move: hClos; rewrite (proper_coordinate_box_closure hW)=> hBox.
rewrite (proper_coordinate_box_closure hZ); split.
  by move=> i; rewrite !ffunE; exact: hBox.
move=> /(hZ.2 _) hIn.
case: hOther=> [hxa|[i [hi hxi]]].
  by have := hab ord0; rewrite -hxa hx0 ltxx.
case: (unliftP ord0 i) hi hxi=> [i' ->|->]; last by rewrite eqxx.
move=> _ hxi; have := hIn i'; rewrite !ffunE.
by case: hxi=> ->; rewrite ltxx // andbF.
Qed.

(** Source for [flat_box_projected_face_recover]:
    xi#p#[(boundary X) restricted B]=(boundary X) restricted
    B, Federer 4.2.3, p. 400. *)
Lemma flat_box_projected_face_recover hQ :
  pushXi j.+1 flat_box_projected_face hQ = E0.
Proof.
apply: flat_box_section_recover=> x hx.
exact: (flat_box_face_restriction_support hW hX hx).1.
Qed.
End Member.

(** Source for [flat_box_rigidity_step]: the inductive step of
    the second proposition, in the dimension form, Federer
    4.2.3, p. 400. *)
Theorem flat_box_rigidity_step (X0 Y0 : CX m) :
  VX W X0 -> VX W Y0 -> Y0 <> 0 -> exists r : R, X0 = r *: Y0.
Proof.
move=> hX hY hY0.
have hRX := flat_box_boundary_representable hW hX.
have hRY := flat_box_boundary_representable hW hY.
pose lX := flat_box_projected_face hX hRX.
pose lY := flat_box_projected_face hY hRY.
have hlX := flat_box_projected_face_space hX hRX.
have hlY := flat_box_projected_face_space hY hRY.
have hlY0 : lY <> 0.
  move=> hZero; apply: hY0.
  apply: (flat_box_face_restriction_injective (hR := hRY) hW hY).
  rewrite -(flat_box_projected_face_recover (hX := hY) (hR := hRY) hlY.1).
  rewrite (current_flat_lipschitz_pushforward_congruence _ _ _ hlY.1
    (@flat_current_zero R h2 j.+1 j.+1 FullY hFullY) hZero).
  exact: current_flat_lipschitz_pushforward_zero.
have [r hr] := IH hZ hlX hlY hlY0.
exists r.
apply: (flat_box_face_dependence (hRX := hRX) (hRY := hRY) hW hX hY).
rewrite -(flat_box_projected_face_recover (hX := hX) (hR := hRX) hlX.1).
rewrite -(flat_box_projected_face_recover (hX := hY) (hR := hRY) hlY.1).
pose hComb := flat_current_linear_combination r hlY.1
  (@flat_current_zero R h2 j.+1 j.+1 FullY hFullY).
rewrite (current_flat_lipschitz_pushforward_congruence _ _ _ hlX.1 hComb
  (_ : lX = r *: lY + 0)); last by rewrite addr0.
rewrite current_flat_lipschitz_pushforward_linear.
by rewrite current_flat_lipschitz_pushforward_zero addr0.
Qed.
End FlatBoxStep.

(** Source for [flat_box_rigidity_dimension]: the class of the
    second proposition is at most one dimensional, Federer
    4.2.3, pp. 399–400, by induction on m. *)
Theorem flat_box_rigidity_dimension (R : realType) (h2 : (1+1:R)!=0) k
    (a b : R_n R k.+1) (W : set (R_n R k.+1)) :
  @is_euclidean_open_coordinate_box R k.+1 a b W ->
  forall X0 Y0, @flat_box_rigidity_space R h2 k W X0 ->
  @flat_box_rigidity_space R h2 k W Y0 -> Y0 <> 0 ->
  exists r : R, X0 = r *: Y0.
Proof.
elim: k a b W=> [|j IH] a b W hW X0 Y0.
  move=> hX hY hY0; exact: (flat_box_rigidity_base hW hX hY hY0).
exact: (flat_box_rigidity_step hW (fun a' b' Z hZ => IH a' b' Z hZ)).
Qed.
