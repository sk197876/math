(** MK2, Lemma 5.3(ii). Compactness supplies a nearest point,
    and the normal residual estimate permits the strict-convexity test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerBoundedness InnerFiniteCompactness
  HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanHomOperator NormDifferentialUP
  InnerConvex InnerNearestUP CompactNearest CompactSetDistanceProfile CompactMetricBounded LipschitzUP MetricLipschitzCompactImage
  MetricDiameterUP MetricDiameter OrthogonalMaps AdjointUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition.
From MK2 Require Import ConvexGraphCoordinates ConvexGraphUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexGraphReach.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R k).
Local Notation J := (Hom Y Z).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hQ := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hQ).
Local Notation OJ := (@euclidean_operator_norm R m k).
Local Notation XM := (inner_metric_space hP).
Local Notation YM := (inner_metric_space hB).

Theorem mk2_5_3_compact_convex_graph_reach (C U : set Y) (v : Y -> Z)
    (D : Y -> J) (K : Y -> Hom Y J) (p : Hom X Y) (q : Hom X Z)
    (j : Hom Y X) (e : Hom Z X) (Delta gamma : R) :
  is_orthogonal_map B P (hom_as_linear j) -> is_orthogonal_map Q P (hom_as_linear e) ->
  is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  is_adjoint Q P (hom_as_linear e) (hom_as_linear q) ->
  (forall z, q z = 0 <-> range j z) -> is_inner_convex C -> C `<=` U -> 0<Delta ->
  (forall x, C x -> has_norm_differential NY NZ U v x (D x)) ->
  (forall x, C x -> has_norm_differential NY OJ U D x (K x)) ->
  (forall x, C x -> forall u w, NZ (K x u w)<=Delta*(NY u*NY w)) ->
  @closed YM C -> @inner_bounded R Y B hB C -> 0<=gamma ->
  (forall x y, C x -> C y -> NZ (v x-v y)<=gamma*NY (x-y)) ->
  let W z := j z+e (v z) in let M := W @` C in
  let d := fine (@extended_metric_diameter R YM C) in
  @compact XM M /\ ((Delta^-1-gamma*d)%:E<=federer1959_reach M)%E.
Proof.
move=> hj he hPj hQe hKer hCv hSub hDelta hD hK hJet hClosed hBd hGamma hLip W M d.
have [hjp heq hW hS hSq] := @mk2_orthogonal_graph_splitting R n m k p q j e hj he hPj hQe hKer.
have hCC : @compact YM C :=
  @inner_finite_basis_boundedly_compact R Y B hB m _ (@coordinate_basisP R m) C hClosed hBd.
have hCW : @compact XM M.
  apply: (@metric_lipschitz_compact_image R YM XM C W hCC).
  have hL : 0<1+gamma by lra.
  exists (1+gamma); split; first exact hL.
  split; first exact: ltW hL.
  move=> x z hx hz; change (N (W x-W z)<=(1+gamma)*NY (x-z)).
  have hEq : W x-W z = j (x-z)+e (v x-v z).
    by rewrite /W opprD addrACA !(linB (hom_linear j)) !(linB (hom_linear e)).
  rewrite hEq; apply: le_trans (inner_norm_triangle hP _ _) _.
  have hJ := orthogonal_map_norm hB hP hj (x-z).
  have hE := orthogonal_map_norm hQ hP he (v x-v z).
  change (N (j (x-z))=NY (x-z)) in hJ.
  change (N (e (v x-v z))=NZ (v x-v z)) in hE.
  rewrite hJ hE mulrDl mul1r.
  exact: lerD (lexx _) (hLip x z hx hz).
split; first exact hCW.
case: (pselect (C !=set0))=> hNE.
- have hDiam := @compact_metric_diameter_finite_value R YM
    (Sub C (mem_set (conj hCC hNE)) : compact_metric_set YM).
  change ((@extended_metric_diameter R YM C)=d%:E) in hDiam.
  have hDiamBound x z (hx : C x) (hz : C z) : NY (x-z)<=d.
    have h := @metric_diameter_upper R YM C _ (@extended_metric_diameter_specification R YM C) x z hx hz.
    by rewrite hDiam lee_fin in h.
  have hNEM : M !=set0.
    have [a ha] := hNE; by exists (W a); exists a.
  have hQContract z : NZ (q z)<=N z.
    rewrite -(@ler_pXn2r R 2%N isT (NZ (q z)) (N z) (inner_norm_nonnegative hQ _) (inner_norm_nonnegative hP _)) hSq.
    exact: ler_wpDl (sqr_ge0 _) (lexx _).
  apply: federer1959_reach_lower=> y hNear.
  have [a hA] := @compact_inner_nearest_exists R X P hP y M hNEM hCW.
  have [x hx hX] := inner_nearest_member_law hA.
  have hDist := (federer1959_distance_nearest y (inner_nearest_member_law hA)).2 hA.
  rewrite hDist lte_fin in hNear.
  have hClose z (hz : C z) : Delta*NZ (q y-v z)<1.
    have hE : q y-v z = q (y-a)+(v x-v z).
      rewrite (linB (hom_linear q)) -hX (hW v x).2.
      by rewrite addrA subrK.
    have hB := le_trans (inner_norm_triangle hQ (q (y-a)) (v x-v z))
      (lerD (hQContract (y-a)) (le_trans (hLip x z hx hz) (ler_wpM2l hGamma (hDiamBound x z hx hz)))).
    have hN : N (y-a)+gamma*d<Delta^-1 by lra.
    have hInv : Delta*NZ (q y-v z)<Delta*Delta^-1.
      rewrite hE ltr_pM2l //; exact: le_lt_trans hB hN.
    by rewrite mulfV ?gt_eqF in hInv.
  have hUnique := (@mk2_5_3_convex_graph_unique R n m k C U v D K p q j e Delta
    hj he hPj hQe hKer hCv hSub hDelta hD hK hJet y hClose).2.
  exists a; split; first exact hA.
  by move=> b hB'; exact: hUnique b a hB' hA.
- rewrite /federer1959_reach; apply: le_ereal_inf_tmp=> volume [a [x hx ha] hVolume].
  by case: hNE; exists x.
Qed.
End ConvexGraphReach.
