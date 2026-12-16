(** MK2, Remark 5.2. Identify the original plane with the first
    coordinate block by an orthogonal transformation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP
  NormRegularity NormRegularityLinearMaps NormDifferentialLinear ProductInnerDifferential
  OrthogonalInjectionSpaces OrthogonalMaps OrthogonalFinite AdjointUP AdjointLaws
  EuclideanBlockCoordinates EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanBlockNorms
  EuclideanSeparatedExteriorNorm.
From Federer1959 Require Import ReachDefinition.
From MK2 Require Import ReachGraphCharts.
From MK2 Require Import RegraphReachTransport RegraphWholeGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphOrthogonalReach.
Variables (R : realType) (m k : nat).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R k).
Local Notation X := (R_n R (m+k)).
Local Notation J := (Hom Y X).
Local Notation H := (Hom Y Z).
Local Notation P := (@euclidean_inner_product R (m+k)).
Local Notation B := (@euclidean_inner_product R m).
Local Notation C := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R (m+k)).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation hNZ := (inner_norm_real_norm hC).
Local Notation OJ := (@euclidean_operator_norm R m (m+k)).
Local Notation OH := (@euclidean_operator_norm R m k).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m (m+k)).
Local Notation hOH := (@euclidean_operator_norm_is_norm R m k).
Local Notation j0 := (@euclidean_first_injection_map R m k).
Local Notation p0 := (@euclidean_first_block_map R m k).
Local Notation q0 := (@euclidean_last_block_map R m k).
Local Notation bP := (@coordinate_basisP R (m+k)).
Local Notation bB := (@coordinate_basisP R m).
Local Notation bC := (@coordinate_basisP R k).

Theorem mk2_5_2_reach (f : Y -> X) (p : Hom X Y) (j : J)
    (D : Y -> J) (K : Y -> Hom Y J) (gamma s : R) :
  0<gamma<1 -> 0<s -> is_orthogonal_map B P (hom_as_linear j) ->
  is_adjoint B P (hom_as_linear j) (hom_as_linear p) -> cancel f p ->
  norm_class hNY hN setT f 2%N ->
  (forall z, has_norm_differential NY N setT f z (D z)) ->
  (forall z, has_norm_differential NY OJ setT D z (K z)) ->
  (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  (forall u v, OJ ((D u-j)-(D v-j))<=s^-1*NY (u-v)) ->
  (s%:E<=federer1959_reach (f @` setT))%E /\
  ((s*((1-gamma^+2)^+2/(1+gamma^+2)))%:E<=s%:E)%E.
Proof.
move=> hGamma hs hj hAdj hfP hf hD hK hLip hLipD.
have [A [hA hAj]] := @orthogonal_injection_transitive R Y X B P hB hP
  m _ (m+k) _ bB bP (hom_as_linear j0) (hom_as_linear j)
  (@euclidean_first_injection_orthogonal R m k) hj.
have [S [hAS [hSA hS]]] := @orthogonal_endomorphism_inverse_exists R X P hP (m+k) _ bP A hA.
pose T := hom_of_linear A.
pose U := hom_comp q0 (hom_of_linear S).
pose h z := U (f z).
have hSN z : N (S z) = N z := orthogonal_map_norm hP hP hS z.
have hTN z : N (T z) = N z := orthogonal_map_norm hP hP hA z.
have hLast z : NZ (q0 z)<=N z.
  have he : N z ^+2 = NY (p0 z)^+2+NZ (q0 z)^+2.
    rewrite !inner_norm_sqr -{1 2}(@euclidean_block_splitK R m k z).
    by rewrite euclidean_block_join_inner.
  rewrite -(@ler_pXn2r R 2%N isT (NZ (q0 z)) (N z) (inner_norm_nonnegative hC _) (inner_norm_nonnegative hP _)) he.
  exact: ler_wpDl (sqr_ge0 _) (lexx _).
have hU z : NZ (U z)<=N z.
  by rewrite /U hom_compE hom_of_linearE; move: (hLast (S z)); rewrite hSN.
have hjU z : U (j z) = 0.
  rewrite /U hom_compE hom_of_linearE -[j z](hAj z) hAS.
  exact: (@euclidean_last_block_first_injection R m k z).
have hFirst u z : B u (p0 z) = P (j0 u) z.
  rewrite -{2}(@euclidean_block_splitK R m k z).
  change (B u (p0 z) = P (@euclidean_block_join R m k (u,0))
    (@euclidean_block_join R m k (p0 z,q0 z))).
  by rewrite euclidean_block_join_inner /= (bil0l (inner_bilinear hC)) addr0.
have hCoordinate z : p0 (S z) = p z.
  apply: (@inner_vectors_ext R Y B hB)=> u.
  rewrite hFirst hAdj.
  change (P (j0 u) (S z) = P (j u) z).
  rewrite -(hAj u) -{2}[z](hSA z).
  exact: (esym (hA (j0 u) (S z))).
have hGraph z : T (mk2_graph_inclusion h z) = f z.
  have hF : p0 (S (f z)) = z by rewrite hCoordinate hfP.
  have hE : mk2_graph_inclusion h z = S (f z).
    rewrite /mk2_graph_inclusion /h /U hom_compE hom_of_linearE -{1}hF.
    exact: (@euclidean_block_splitK R m k (S (f z))).
  by rewrite hE /T hom_of_linearE hSA.
have hSharp z : h z = U (f z-j z) by rewrite (linB (hom_linear U)) hjU subr0.
have hUL : norm_bounded_linear N NZ U.
  exists 1; split; first exact: ler01.
  by move=> z; rewrite mul1r; exact: hU.
have hClass := @norm_class_postcompose_linear R Y X Z NY N NZ hNY hN hNZ setT f U 2%N hUL hf.
pose J0 := @HomMap R J H (fun F=>hom_comp U F)
  (introT (asboolP _) (@hom_postcompose_linear R Y X Z U)).
have hJ0 F : OH (J0 F)<=OJ F.
  apply: (@hom_operator_norm_least R Y Z B C hB hC m _ bB _ _
    (hom_operator_norm_nonnegative hB hP bB F))=> z.
  change (NZ (hom_comp U F z)<=OJ F*NY z).
  rewrite hom_compE.
  exact: le_trans (hU _) (@hom_operator_norm_bound R Y X B P hB hP m _ bB F z).
have hJ0L : norm_bounded_linear OJ OH J0.
  exists 1; split; first exact: ler01.
  by move=> z; rewrite mul1r; exact: hJ0.
have hJet z := @norm_differential_postcompose_linear R Y X Z NY N NZ hNY hN hNZ
  setT f z (D z) U hUL (hD z).
have hKjet z := @norm_differential_postcompose_linear R Y J H NY OJ OH hNY hOJ hOH
  setT D z (K z) J0 hJ0L (hK z).
have hLipH u v : NZ (h u-h v)<=gamma*NY (u-v).
  rewrite !hSharp -(linB (hom_linear U)); exact: le_trans (hU _) (hLip u v).
have hLipJ u v : OH (J0 (D u)-J0 (D v))<=s^-1*NY (u-v).
  rewrite -(linB (hom_linear J0)); apply: le_trans (hJ0 _) _.
  by move: (hLipD u v); rewrite opprB addrA subrK.
have [_ hReach] := @mk2_5_2_whole_graph_reach R m k h (fun z=>J0 (D z))
  (fun z=>hom_comp J0 (K z)) gamma s hGamma hs hClass hJet hKjet hLipH hLipJ.
have hSurj z : exists x, T x = z by exists (S z); exact: hSA.
have hImg := @mk2_orthogonal_image_reach_lower R (m+k) (m+k) _ T s hSurj hTN hReach.
have hSets : T @` (mk2_graph_inclusion h @` setT) = f @` setT.
  apply/seteqP; split=> z.
  - move=> [a [x _ <-] <-]; exists x; first exact Logic.I.
    by rewrite hGraph.
  - move=> [x _ <-]; exists (mk2_graph_inclusion h x); first by exists x.
    exact: hGraph.
split; first by rewrite hSets in hImg.
rewrite lee_fin.
suff hRat : (1-gamma^+2)^+2/(1+gamma^+2)<=1.
  by move: (ler_wpM2l (ltW hs) hRat); rewrite mulr1.
have h0 := sqr_ge0 gamma.
have h1 := lerXn2r 2%N (ltW (andP hGamma).1) (@ler01 R) (ltW (andP hGamma).2).
rewrite expr1n in h1.
have hDn : 0<1+gamma^+2 by lra.
rewrite ler_pdivrMr // mul1r.
have hd0 : 0<=1-gamma^+2 by rewrite subr_ge0.
have hd1 : 1-gamma^+2<=1 by rewrite lerBlDr lerDl.
have hSq := lerXn2r 2%N hd0 (@ler01 R) hd1.
rewrite expr1n in hSq.
apply: le_trans hSq _; lra.
Qed.
End RegraphOrthogonalReach.
