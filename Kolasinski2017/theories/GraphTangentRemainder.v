(** Kolasiński (2017), Corollary 4.3, p. 867.
    The two displayed comparisons for the slope and the remainder
    of the differentiable graph in orthogonal coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates EuclideanHomOperator NormDifferentialUP TangentConeUP.
From Allard Require Import AllardOrthogonalProjectors.
From Kolasinski2017 Require Import GraphSlopeProjection GraphRemainderComparison GraphTangentCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphTangentRemainder.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R (n-m)).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R (n-m)).
Local Notation H := (Hom X X).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OW := (@euclidean_operator_norm R m (n-m)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).
Local Notation Tan S x := (norm_tangent_cone N S x).
Local Notation Id := (hom_of_linear (linear_id X)).

Theorem kolasinski_2017_4_3 (p : Hom X Y) (j : Hom Y X) (k : Hom Z X)
    (s t : H) (A : set Y) (f : Y -> Z) (Sigma : set X) (a : X) (D : Hom Y Z) :
  proj s -> proj t -> kolasinski_2017_graph_coordinates p j k t ->
  Sigma a -> Sigma `<=` (kolasinski_2017_4_1_graph j k f @` A) ->
  (forall z, s z = z <-> Tan Sigma a z) ->
  has_norm_differential NY NZ A f (p a) D ->
  ON (s-t)^+2 = OW D^+2/(1+OW D^+2) /\
  forall b, Sigma b ->
    let x := p a in let y := p b in
    let u := f y-f x-D (y-x) in let v := (Id-s) (b-a) in
    N v<=NZ u /\ NZ u<=(1-OW D/Num.sqrt (1+OW D^+2))^-1*N v.
Proof.
move=> hs ht hCoor ha hSub hProj hD.
pose F := kolasinski_2017_4_1_graph j k f.
pose L := kolasinski_2017_graph_linear j k D.
pose eta := hom_comp k (hom_comp D p).
have hF := kolasinski_2017_graph_base f hCoor.
have hGraph := kolasinski_2017_graph_tangent_of_subset hs hCoor ha hSub hProj hD.
have hEtaNorm := kolasinski_2017_graph_derivative_norm D ht hCoor.
have [hJ hT hNJ hNK hK] := hCoor.
have hCoord z (hz : Sigma z) : z = F (p z).
  have [y _ he] := hSub z hz.
  by rewrite -he hF.
have hEta z : eta (t z) = eta z.
  by rewrite /eta !hom_compE hT hom_compE hJ.
have hEtaN z : t (eta z) = 0.
  by rewrite hT /eta !hom_compE hK (lin0 (hom_linear j)).
split.
- by rewrite (kolasinski_2017_4_2_projection_gap hs ht hEta hEtaN hGraph) hEtaNorm.
move=> b hb x y u v.
pose uc := k u.
have hu : t uc = 0 by rewrite /uc hT hom_compE hK (lin0 (hom_linear j)).
have haE : a = F x := hCoord a ha.
have hbE : b = F y := hCoord b hb.
have hChord : b-a = j (y-x)+k (f y-f x).
  rewrite {1}haE {1}hbE /F /kolasinski_2017_4_1_graph
    (linB (hom_linear j)) (linB (hom_linear k)).
  by rewrite opprD addrACA.
have hE : b-a-uc = L (y-x).
  rewrite hChord /uc /u /L /kolasinski_2017_graph_linear hom_addE hom_compE.
  rewrite (linB (hom_linear k) (f y-f x) (D (y-x))).
  by rewrite opprB addrACA subrr addr0.
have hFix : s (b-a-uc) = b-a-uc.
  rewrite hE; apply/(hGraph _).
  exists (j (y-x)); split.
  - by rewrite hT hom_compE hJ.
  - by rewrite /L /kolasinski_2017_graph_linear /eta hom_addE !hom_compE hJ.
have hPair := @kolasinski_2017_4_3_remainder_comparison R n m s t eta (b-a) uc
  hs ht hEta hEtaN hGraph hu hFix.
by move: hPair; rewrite /uc hNK hEtaNorm.
Qed.
End GraphTangentRemainder.
