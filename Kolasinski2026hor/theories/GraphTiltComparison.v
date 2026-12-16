(** MK2, Corollary 5.5. Apply the projection-gap inequality at
    the two graph points and bound the height term by Lemma 5.4. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetricContinuity
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP NormDifferentialEnlarge
  OrthogonalMaps AdjointUP InnerNearestUP TangentConeUP.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity ReachDefinition.
From Allard Require Import AllardOrthogonalProjectors.
From MK2 Require Import RegraphSectionChart RegraphBaseAngle
  GraphHeightComparison GraphTiltProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphTiltComparison.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation J := (Hom Y X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).
Local Notation Tan M z := (norm_tangent_cone N M z).

Theorem mk2_5_5_graph_tilt (f : Y -> X) (p : Hom X Y) (j : J) (W : set Y) (D : Y -> J)
    (gamma K : R) (a : X) (T : H) :
  is_orthogonal_map B P (hom_as_linear j) -> is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  cancel f p -> 0<gamma -> (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  proj T -> 0<=K ->
  (forall z, W z -> has_norm_differential NY N W f z (D z)) ->
  (forall u v, W u -> W v -> OJ (D u-D v)<=K*NY (u-v)) ->
  let M := f @` setT in let c := federer1959_nearest_point M a in let b := f (p a) in
  federer1959_unp M a -> (forall z, NY (z-p c)<=3*N (a-c) -> W z) ->
  exists S Sb : H, proj S /\ proj Sb /\
    (forall z, S z = z <-> Tan M c z) /\ (forall z, Sb z = z <-> Tan M b z) /\
    [ /\ `|ON (T-S)-ON (T-Sb)|<=ON (S-Sb),
      ON (S-Sb)<=OJ (D (p c)-D (p b)),
      OJ (D (p c)-D (p b))<=K*N (b-c) &
      K*N (b-c)<=K*gamma*Num.sqrt (1+gamma^+2)*fine (federer1959_distance M a) ].
Proof.
move=> hj hAdj hSection hGamma hLip hT hK hD hDLip M c b hUnp hW.
have [hc hUnique] := federer1959_nearest_point_specification hUnp.
have hcM := inner_nearest_member_law hc.
have hFeet : f (p c) = c.
  have [u _ hu] := hcM.
  by rewrite /c -hu hSection.
have hPb : p b = p a := hSection (p a).
have hb : M b by exists (p a).
have hVert : p (a-b) = 0 by rewrite (linB (hom_linear p)) hPb subrr.
have hPN z : NY (p z)<=N z.
  case: (eqVneq (NY (p z)) 0)=> [->|hneq]; first exact: inner_norm_nonnegative.
  have hJN : N (j (p z)) = NY (p z) := orthogonal_map_norm hB hP hj (p z).
  have h := le_trans (ler_norm _) (inner_cauchy hP (j (p z)) z).
  have hPair : P (j (p z)) z = B (p z) (p z) := esym (hAdj (p z) z).
  rewrite hJN hPair -(inner_norm_sqr hB) in h.
  have hpp : 0<NY (p z) by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym.
  by move: h; rewrite expr2 ler_pM2l.
have hWc : W (p c).
  apply: hW; rewrite subrr inner_norm0; exact: mulr_ge0 (ler0n R 3) (inner_norm_nonnegative hP _).
have hDfull x (hx : W x) : has_norm_differential NY N setT f x (D x).
  exact: (norm_differential_enlarge (fun _ _=>Logic.I) (hD x hx)).
have [hNear hHeight hChord hChain hOffset] := @mk2_5_4_height_comparison R n m f p j gamma a b c
  hj hAdj hSection hGamma hLip hb hc hVert (fun _=>ex_intro _ (D (p c)) (hDfull _ hWc)).
have hWb : W (p b).
  apply: hW; rewrite hPb -(linB (hom_linear p)).
  apply: le_trans (hPN _) _.
  by rewrite -{1}[N (a-c)]mul1r ler_wpM2r ?inner_norm_nonnegative ?ler1n.
have hDc := hDfull (p c) hWc.
have hDb := hDfull (p b) hWb.
have [hpC _] := @mk2_5_2_original_graph_derivative_bound R n m f p j (D (p c)) (p c) gamma
  (ltW hGamma) hSection hDc hLip.
have [hpB _] := @mk2_5_2_original_graph_derivative_bound R n m f p j (D (p b)) (p b) gamma
  (ltW hGamma) hSection hDb hLip.
have [S [hS hSI]] := @mk2_injective_range_projector R n m (D (p c)) (can_inj hpC).
have [Sb [hSb hSbI]] := @mk2_injective_range_projector R n m (D (p b)) (can_inj hpB).
have hTC : Tan M c = range (D (p c)).
  by rewrite -{1}hFeet (@mk2_graph_section_tangent R n m f p (D (p c)) (p c) hSection hDc).
have hTB : Tan M b = range (D (p b)).
  have hFb : f (p b)=b by rewrite hPb.
  rewrite -{1}hFb.
  exact: (@mk2_graph_section_tangent R n m f p (D (p b)) (p b) hSection hDb).
exists S,Sb; split=> //; split=> //; split; first by rewrite hTC.
split; first by rewrite hTB.
split.
- have he := @real_norm_change_bound R H ON (@euclidean_operator_norm_is_norm R n n) (T-S) (T-Sb).
  have hDel : (T-S)-(T-Sb)=Sb-S by rewrite opprB [Sb-T]addrC addrACA subrr add0r addrC.
  have hSym : ON (Sb-S)=ON (S-Sb) := hom_operator_norm_distC hP hP (@coordinate_basisP R n) Sb S.
  by rewrite hDel hSym in he.
- exact: (@mk2_5_5_graph_projection_gap R n m p (D (p c)) (D (p b)) S Sb hpC hPN hS hSb hSI hSbI).
- have hCap := hDLip _ _ hWc hWb.
  have he := hPN (c-b).
  have hN : N (c-b)=N (b-c) by rewrite -[c-b]opprB inner_normN.
  rewrite (linB (hom_linear p)) hN in he.
  exact: le_trans hCap (ler_wpM2l hK he).
- have hDist := (federer1959_distance_nearest a hcM).2 hc.
  rewrite hDist.
  change (is_true (K*N (b-c)<=K*gamma*Num.sqrt (1+gamma^+2)*N (a-c))).
  have he := ler_wpM2l hK (le_trans hChord hChain).
  by rewrite !mulrA in he.
Qed.
End GraphTiltComparison.
