(** Federer (1969), 5.2.5, pp. 538–539. The higher
    derivative fields used in the estimates come from
    the actual sealed graphs. They are smooth into
    their normalized Hilbert targets. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanStiefelInnerSplitting InnerNorm InnerProductUP HilbertFormCompactness RealNormUP
  NormRegularity NormClassHigherUP NormHigherDifferential NormHigherDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm
  PartialFunctionExtensionSealed SobolevHilbertDifferential
  EllipticDifferentialHilbertInner EllipticIteratedHilbertRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticJetFields.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Local Notation length j := (sobolev_hilbert_differential_length hY e (ev j)).
Variables (U : set X) (f : X -> Y).

(** Source for [elliptic_jet]: the actual D^q f of Federer
    5.2.5, pp. 538–539. Its domain is given by the graph
    laws of 3.1.11, pp. 218–219. The total representative
    is used only in fields integrated on that domain. *)
Definition elliptic_jet q := @PartialFunctionExtension.value X (Z q)
  (@norm_higher_differential R X Y NX NY GX GY Z ev ZN hZ U f q) 0.

(** Source for [elliptic_jet_actual]: smoothness gives
    the original higher differential at every point of
    the original open ball, Federer 5.2.5, p. 538. *)
Lemma elliptic_jet_actual q x :
  norm_class_all_orders GX GY U f -> U x ->
  has_norm_higher_differential NX ev ZN U f q x (elliptic_jet q x).
Proof.
move=> hf hx; have [_ [G [hG _]]] := hf q.
have hGraph := (@norm_higher_differential_graph R X Y NX NY GX GY Z ev ZN hZ
  U f q x (G x)).2 (hG x hx).
rewrite /elliptic_jet (PartialFunctionExtension.laws _ hGraph).
exact: (hG x hx).
Qed.

(** Source for [elliptic_jet_hilbert_regular]: the Hilbert
    target for the application of 5.2.4 to D^q f, and the
    grouped factorial identity, Federer 5.2.5, p. 539. *)
Theorem elliptic_jet_hilbert_regular q :
  norm_class_all_orders GX GY U f ->
  exists (H : Z q -> Z q -> R) (hH : is_inner_product H),
    (forall z, inner_norm hH z = length q z) /\
    let G := inner_norm_real_norm hH in
    let P := fun i => @ContinuousMultilinear.space R i X (Z q) NX (inner_norm hH) GX G in
    let ep := fun i => @ContinuousMultilinear.evaluation R i X (Z q) NX (inner_norm hH) GX G in
    let PN := fun i => @ContinuousMultilinear.norm R i X (Z q) NX (inner_norm hH) GX G in
    forall i, norm_class GX G U (elliptic_jet q) i /\
    forall x (p : P i), U x ->
      has_norm_higher_differential NX ep PN U (elliptic_jet q) i x p ->
      (q+i)`!%:R * (length (q+i)%N (elliptic_jet (q+i)%N x))^+2 =
      q`!%:R * (i`!%:R * (sobolev_hilbert_differential_length hH e (ep i) p)^+2).
Proof.
move=> hf.
have [H [hH [hLength hBound]]] := @elliptic_differential_hilbert_inner_exists R X Y (Z q)
  (@euclidean_inner_product R m) (@euclidean_inner_product R k) hX hY m q e
  (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m) (ev q) (ZN q) (hZ q).
exists H,hH; split=> // G P ep PN i.
pose O := continuous_multilinear_norm_is_norm GY (hZ q).
pose W j := @ContinuousMultilinear.space R j X (Z q) NX (ZN q) GX O.
pose ew j := @ContinuousMultilinear.evaluation R j X (Z q) NX (ZN q) GX O.
pose WN j := @ContinuousMultilinear.norm R j X (Z q) NX (ZN q) GX O.
have hW j := @ContinuousMultilinear.laws R j X (Z q) NX (ZN q) GX O.
have hP j := @ContinuousMultilinear.laws R j X (Z q) NX (inner_norm hH) GX G.
have [hClass hGroup] := @elliptic_iterated_differential_hilbert_class R X Y
  (@euclidean_inner_product R m) (@euclidean_inner_product R k) hX hY Z ev ZN hZ m q i e
  H hH W P ew WN ep PN hW hP U f (elliptic_jet q) hLength hBound (hf (q+i)%N)
  (fun x hx => @elliptic_jet_actual q x hf hx).
split; first exact: hClass.
move=> x p hx hp; exact: (hGroup x hx _ p (@elliptic_jet_actual (q+i)%N x hf hx) hp).
Qed.
End EllipticJetFields.
