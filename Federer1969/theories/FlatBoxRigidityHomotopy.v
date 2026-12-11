(** Federer (1969), 4.2.3, p. 399, second proposition, the
    homotopy step: with A={x: x_1=a_1}, f(x)=(a_1,x_2,...,x_m),
    g(x)=x and h(t,x)=(1-t)f(x)+t g(x), Federer infers from
    4.1.9 that X=h#([0,1] x [(boundary X) restricted B]),
    because g#X=X, f#X=0 (im f lies in A), and h maps
    R x [(Bdry W) minus B] into finitely many m-1 dimensional
    affine subspaces. Here the same homotopy formula (4.1.9 in
    the affine form of 4.1.14) yields the vanishing assertion
    used for injectivity: if X in F_m(R^m) and spt(boundary X)
    lies in the union of the faces of Clos W other than B, then
    X=0. The degree m+1 chain vanishes in R^m (4.1.10) and the
    other two terms are flat top-dimensional currents with
    Lebesgue null support (4.1.18). Coordinates are indexed from
    0, so Federer's x_1 is [x ord0]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations NormClassOneUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps EuclideanAffineSmooth
  LipschitzUP CurrentDomain CurrentSpaces CurrentBoundary FlatCurrentsUP
  CurrentLocallyFlatBoundary CurrentBoundarySupport CurrentAboveDimension
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatIdentityPushforward CurrentTopFlatNullSupport
  CurrentAffineSegmentHull CurrentLipschitzAffineChainUP
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainSupport
  CurrentLipschitzAffineHomotopyFormula EuclideanCoordinateHyperplaneNull
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostBasic
  MeasureFiniteUnionBound MeasureSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [box_face_map]: the map
    f(x)=(a_1,x_2,...,x_m) of Federer 4.2.3, p. 399, with the
    replaced coordinate j and value c as parameters. *)
Definition box_face_map (R : realType) m (j : 'I_m) (c : R) (x : R_n R m) :
    R_n R m :=
  [ffun i => if i == j then c else x i].

Section BoxFaceMap.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables (j : 'I_m) (c : R).

(** Source for [box_face_map_affine]: f is affine, Federer 4.2.3,
    p. 399 (2.7.16, p. 133). *)
Lemma box_face_map_affine : is_affine_map (box_face_map j c).
Proof.
move=> v w s t hst; apply/ffunP=> i; rewrite !ffunE.
by case: (i == j); rewrite // -mulrDl hst mul1r.
Qed.

(** Source for [box_face_map_local]: f is locally Lipschitzian,
    as required by 4.1.14 in Federer 4.2.3, p. 399. *)
Lemma box_face_map_local :
  @is_locally_metric_lipschitz R XT XT FullX (box_face_map j c).
Proof.
exact: (@norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX FullX
  (box_face_map j c) ((@norm_class_firstP R X X NX NX hNX hNX FullX
    (box_face_map j c)).1 (@euclidean_affine_map_smooth R m m FullX hFullX
      (box_face_map j c) box_face_map_affine 1%N))).
Qed.

(** Source for [box_face_homotopy_coordinate]: the coordinates of
    h(t,x)=(1-t)f(x)+t x, Federer 4.2.3, p. 399. *)
Lemma box_face_homotopy_coordinate (t : R) (x : X) i :
  ((1 - t) *: box_face_map j c x + t *: x) i =
    if i == j then (1 - t) * c + t * x i else x i.
Proof.
rewrite !ffunE; case: (i == j)=> //.
by rewrite -mulrDl subrK mul1r.
Qed.
End BoxFaceMap.

Section FlatBoxHomotopy.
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
Local Notation C j := (@current_space R h2 m FullX hFullX j).
Local Notation spt j := (@current_support R h2 m FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 m j FullX hFullX).
Local Notation Flat j := (@is_flat_current R h2 m j FullX hFullX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables a b : X.

(** Source for [box_other_faces]: the union of the faces of
    Clos W other than B={x: x_1=b_1}, enlarged to the affine
    hyperplanes containing them, Federer 4.2.3, p. 399. *)
Definition box_other_faces : set X :=
  [set x | x ord0 = a ord0 \/
    exists i, i != ord0 /\ (x i = a i \/ x i = b i)].

Let hFImage (x : X) (_ : FullX x) : FullX (box_face_map ord0 (a ord0) x) :=
  Logic.I.
Let hIdImage (x : X) (_ : FullX x) : FullX x := Logic.I.
Let hFLocal := @box_face_map_local R m ord0 (a ord0).
Let hIdLocal : @is_locally_metric_lipschitz R XT XT FullX (fun x => x) :=
  @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX FullX
    (fun x => x) ((@norm_class_firstP R X X NX NX hNX hNX FullX
      (fun x => x)).1 (@euclidean_affine_map_smooth R m m FullX hFullX
        (fun x => x) (linear_affine_map idfun) 1%N)).

(** Source for [box_hyperplanes_null]: a finite union of
    coordinate hyperplanes is L^m null, supporting "a finite family
    of m-1 dimensional affine subspaces", Federer 4.2.3, p. 399. *)
Lemma box_hyperplanes_null :
  Leb (\bigcup_(i : 'I_m) ([set x : X | x i = a i] `|` [set x | x i = b i]))
    = 0%E.
Proof.
have hm := euclidean_lebesgue_is_measure R m.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: le_trans (measure_finite_union_bound _ hm) _.
rewrite big1 ?lexx // => i _.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: le_trans (measure_binary_cover hm (fun x hx => hx)) _.
by rewrite !euclidean_coordinate_hyperplane_null adde0.
Qed.

(** Source for [box_face_homotopy_vanish]: if X in F_m(R^m) and
    spt(boundary X) lies in the other faces, then X=0, the
    vanishing assertion behind X=h#([0,1] x [(boundary X)
    restricted B]) in Federer 4.2.3, p. 399. *)
Theorem box_face_homotopy_vanish (X0 : C m) (hFlat : Flat m X0) :
  spt k (bd k X0) `<=` box_other_faces -> X0 = 0.
Proof.
move=> hFaces.
have hm := euclidean_lebesgue_is_measure R m.
pose N := \bigcup_(i : 'I_m) ([set x : X | x i = a i] `|` [set x | x i = b i]).
have hNull : forall (Z : C m), Flat m Z -> spt m Z `<=` N -> Z = 0.
  move=> Z hZ hZN; apply: current_top_flat_null_support=> //.
  exact: (@measure_null_subset R _ Leb hm _ N hZN box_hyperplanes_null).
have hBand t x (ht : 0 <= t <= 1) (hx : spt m X0 x) :
    FullX ((1 - t) *: box_face_map ord0 (a ord0) x + t *: x) := Logic.I.
have hFormula := @current_lipschitz_affine_homotopy_positive_formula R h2 m m
  FullX FullX hFullX hFullX (box_face_map ord0 (a ord0)) (fun x => x)
  hFImage hIdImage hFLocal hIdLocal k X0 hFlat hBand.
rewrite (@current_above_dimension R h2 m m.+1 (ltnSn m) FullX hFullX
  (CurrentLipschitzAffineChain.value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  in hFormula.
rewrite (@current_flat_lipschitz_identity_pushforward R h2 m m FullX hFullX
  hIdImage hIdLocal X0 hFlat) in hFormula.
have hF : @CurrentFlatLipschitzPushforward.value R h2 m m m FullX FullX
    hFullX hFullX (box_face_map ord0 (a ord0)) hFImage hFLocal X0 hFlat = 0.
  apply: hNull; first exact: (CurrentFlatLipschitzPushforward.laws _ _ _ _ _ _ _
    _ _ _ _ _ _ hFlat).1.
  move=> y hy.
  have [x _ <-] := @current_flat_lipschitz_pushforward_support R h2 m m m
    FullX FullX hFullX hFullX _ hFImage hFLocal X0 hFlat y hy.
  by exists ord0=> //; left; rewrite /= ffunE eqxx.
move: hFormula; rewrite hF subr0 linear0 add0r=> ->.
apply: hNull.
  exact: (CurrentLipschitzAffineChain.laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1.
move=> y hy.
have [t [x [/andP [ht0 ht1] [hx <-]]]] :=
  current_lipschitz_affine_chain_support hy.
case: (hFaces x hx)=> [hx0|[i [hi hxi]]].
  exists ord0=> //; left.
  by rewrite /= box_face_homotopy_coordinate eqxx hx0 -mulrDl subrK mul1r.
exists i=> //.
by rewrite /= box_face_homotopy_coordinate (negbTE hi).
Qed.
End FlatBoxHomotopy.
