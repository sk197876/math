(** Isakov (1987), proof of Theorem 2, pp. 284–285. For the
    Hölder estimate on the highest jet, differentiate the Whitney
    extension once on the complement of the closed set. In
    Federer's 3.1.14 estimate, the term of order k+1 of the polynomial
    difference vanishes and the remaining terms have one inverse
    power of the distance to the closed set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap classical_sets
  cardinality reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP SymmetricForms
  PolynomialFunctions PolynomialRepresentations PolynomialTaylor
  SymmetricOperatorNormUP SymmetricOperatorNorm SymmetricOperatorBoundary
  ContinuousMultilinearUP ContinuousMultilinearNorm NormDifferentialUP
  NormHigherDifferentialUP NormHigherDifferentialLocal NormClassHigherUP NormClassHigherFields
  InnerNearestUP MetricClosedBalls
  FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionBallCoverUP
  EuclideanPartitionFamilyUP EuclideanPartitionOverlapNeighborhood
  WhitneyModulusUP WhitneyPolynomialDifferenceBound ScalarVectorLeibnizBound
  WhitneyNearestCenters WhitneyOverlapGeometry WhitneyExtensionFunction
  WhitneyDerivativeSums WhitneyFormBridge WhitneyBoundaryEstimate PolynomialTaylorExactExpansion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HolderWhitneyHigherEstimate.
Variable R : realType.
Variable m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Variable Y : lmodType R.
Variable NY : Y->R.
Hypothesis hNY : is_real_norm NY.
Variable Z : nat->lmodType R.
Variable ev : forall i, {ffun 'I_i->R_n R m}->Hom (Z i) Y.
Variable ZN : forall i, Z i->R.
Hypothesis hZ : forall i, is_continuous_multilinear_space N NY (@ev i) (@ZN i).
Variable W : nat->lmodType R.
Variable ew : forall i, {ffun 'I_i->R_n R m}->Hom (W i) R^o.
Variable WN : forall i, W i->R.
Hypothesis hW : forall i, is_continuous_multilinear_space N (fun t : R^o=>`|t|) (@ew i) (@WN i).
Variable A : set X.
Hypothesis hA : closed A.
Hypothesis hne : A !=set0.
Variable k : nat.
Variable P : X->PolynomialFunction (R_n R m) Y.
Hypothesis hdeg : forall a, A a -> (polynomial_degree (P a)<=k)%N.
Variable xi : X->X.
Hypothesis hxi : forall s, is_inner_nearest (@euclidean_inner_productP R m) s A (xi s).
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Local Notation h := (federer_cover_radius Phi).
Variable S : set X.
Variables (sigma : X->R) (v : X->X->R).
Hypothesis hS : is_federer_partition_ball_cover Phi S.
Hypothesis hfamily : is_euclidean_partition_family ew WN Phi S sigma v.
Variable V : nat->R.
Hypothesis hV0 : forall i, 0<=V i.
Hypothesis hV : forall s, S s -> forall i x (z : W i), U x ->
  has_norm_higher_differential N ew WN U (v s) i x z -> @WN i z<=V i/(h x)^+i.
Variable DP : PolynomialFunction (R_n R m) Y->forall i, X->Z i.
Hypothesis hDP : forall Q i x u, @ev i u (DP Q i x)=polynomial_taylor_coefficient Q i x [tuple u j | j<i].
Hypothesis hDPd : forall (Q : PolynomialFunction (R_n R m) Y) i x,
  has_norm_higher_differential N ev ZN (fun _=>True) Q i x (DP Q i x).
Local Notation g := (whitney_extension P xi hfamily).
Local Notation Sx := (fun x=>lipschitz_radius_overlap S h 10 10 x).
Local Notation C a := (A `&` metric_closed_ball a 2).

Local Notation i := (k.+1).
Local Notation t x := (N (x-xi x)).

Lemma isakov_2_whitney_summand_above_degree (a x s : X) (rho : R) (z : Z i) :
  A a -> U x -> N (x-a)<=1/4 -> Sx x s -> 0<=rho ->
  (whitney_modulus NY k P (C a) (6*N (x-xi x))<=rho%:E)%E ->
  has_norm_higher_differential N ev ZN (fun _=>True)
    (whitney_difference_summand P xi v (P (xi x)) s) i x z ->
  @ZN i z <= rho/t x*@whitney_sum_constant R k V i.
Proof.
move=>ha hx hxa hs hrho hmod hz.
have hsS : S s := hs.1.
have [hpos [_ [hrad _]]] := whitney_nearest_geometry hne hxi ha hx hxa.
have [_ [_ [_ hsb]]] := whitney_overlap_geometry hA hne hxi hS ha hx hxa hs.
have hbC := whitney_center_in_cap hne hxi ha hx hxa.
have hcC := whitney_overlap_center_in_cap hA hne hxi hS ha hx hxa hs.
have hCA : C a `<=` A by move=>y [hy _].
have hU : forall y, U y -> norm_domain_interior N U y.
  exact: (inner_open_norm_domain (whitney_union_open hA)).
have [Dv [hDv _]] := norm_class_higher_fields hN (@scalar_absolute_value_norm R) hW
  (partition_family_global_smooth hfamily hsS i).
have hhx : h x=N (x-xi x)/20 by lra.
have hF : forall j, (j<=i)%N -> @WN j (Dv j x)<=V j/(h x)^+j.
  move=>j hj; apply: (hV hsS hx).
  apply: (norm_higher_differential_open_restriction hN (@scalar_absolute_value_norm R) hW
    (v s) (fun _ _=>I) hU hx (Dv j x)).1.
  exact: (hDv j hj x I).
have hG : forall j, (j<=k)%N -> @ZN j (DP (P (xi s)) j x-DP (P (xi x)) j x)<=
    rho*(7*N (x-xi x))^+(k-j)/((k-j)`!)%:R.
  move=>j hj.
  apply: (whitney_coefficient_difference_bound hNY hZ hDP).
  apply: le_trans (whitney_translated_pair_bound hNY hdeg x hCA hrho hmod hcC hbC hsb hj) _.
  rewrite lee_fin; apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
  have h1 : 0<=N (x-xi x)+N (xi s-xi x).
    exact: addr_ge0 (real_seminorm_nonnegative hN.1 _) (real_seminorm_nonnegative hN.1 _).
  have h2 : 0<=7*N (x-xi x) := mulr_ge0 (ler0n _ _) (real_seminorm_nonnegative hN.1 _).
  apply: ler_pM hrho (exprn_ge0 _ h1) (lexx rho) _.
  apply: (lerXn2r _ h1 h2); lra.
have zero_DP a' : A a' -> DP (P a') i x=0.
  move=> Aa; apply: (continuous_multilinear_extensional (hZ i))=>u.
  by rewrite hDP (@polynomial_taylor_coefficient_above_degree R (@pchar_num R) _ _ (P a') i x (hdeg Aa))
    !linear0 ?sform_zeroE.
pose G (j : nat) := if (j<=k)%N then rho*(7*t x)^+(k-j)/((k-j)`!)%:R else 0.
have bound_G j : (j<=i)%N -> @ZN j (DP (P (xi s)) j x-DP (P (xi x)) j x)<=G j.
  move=> ji; rewrite /G; case jk: (j<=k)%N; first exact: hG.
  have lkj : (k < j)%N by rewrite ltnNge jk.
  have -> : j = i.
    by apply/eqP; rewrite eqn_leq ji lkj.
  by rewrite (zero_DP _ hcC.1) (zero_DP _ hbC.1) subrr
    (real_seminorm_zero (continuous_multilinear_norm_is_norm hNY (hZ i)).1).
have hleib := norm_scalar_vector_higher_differential_bound hN hNY hZ hW (A:=fun _=>True)
  (phi:=v s) (f:=fun y : X=>P (xi s) y-P (xi x) y) (k:=i) (a:=x)
  (Dphi:=fun j=>Dv j x) (Df:=fun j=>DP (P (xi s)) j x-DP (P (xi x)) j x)
  (F:=fun l=>V l/(h x)^+l) (G:=G) (i:=i) (z:=z) I
  (partition_family_global_smooth hfamily hsS i)
  (whitney_polynomial_difference_class hNY hZ (P (xi s)) (P (xi x))
    (@whitney_whole_space_interior R m) i)
  (fun j hj=>hDv j hj x I)
  (fun j _=>whitney_polynomial_difference_field hNY hZ hDPd (P (xi s)) (P (xi x)) j x)
  hF bound_G (leqnn i) hz.
apply: le_trans hleib _.
rewrite /whitney_sum_constant big_distrr.
apply: ler_sum=>j _.
case jk : (j<=k)%N; last first.
- rewrite /G jk mulr0 mulr0.
  apply: mulr_ge0; first exact: divr_ge0 hrho (ltW hpos).
  apply: mulr_ge0; first exact: ler0n.
  apply: divr_ge0; last exact: ler0n.
  by rewrite !mulr_ge0 ?hV0 ?exprn_ge0 ?ler0n.
have ij : (i-j=(k-j).+1)%N by rewrite subSn.
have exact_term : V (i-j)%N/(h x)^+(i-j)*G j =
    (rho/t x)*(V (i-j)%N*7^+(k-j)*20^+(i-j)/((k-j)`!)%:R).
  rewrite /G jk hhx !expr_div_n invf_div !exprMn.
  set remaining := (k-j)%N.
  set b := (i-j)%N.
  change (b=remaining.+1)%N in ij.
  have inv_power : ((t x)^+b)^-1 = (t x)^-remaining*(t x)^-1.
    by rewrite ij exprSr invfM.
  rewrite inv_power.
  have unit : (t x)^-remaining*(t x)^+remaining = 1 by apply: mulVf; exact: (expf_neq0 _ (lt0r_neq0 hpos)).
  have algebra :
    V b*(20^+b*((t x)^-remaining*(t x)^-1))*(rho*(7^+remaining*(t x)^+remaining)/((remaining)`!)%:R) =
    ((t x)^-remaining*(t x)^+remaining)*(rho/t x*(V b*7^+remaining*20^+b/(remaining`!)%:R)) by ring.
  by rewrite algebra unit mul1r.
by rewrite exact_term mulrCA.
Qed.

Theorem isakov_2_whitney_extension_above_degree (a x : X) (rho : R) (z : Z i) :
  A a -> U x -> N (x-a)<=1/4 -> 0<=rho ->
  (whitney_modulus NY k P (C a) (6*N (x-xi x))<=rho%:E)%E ->
  has_norm_higher_differential N ev ZN U g i x z ->
  @ZN i z <= @whitney_nearest_constant R m k V i*rho/t x.
Proof.
move=>ha hx hxa hrho hmod hz.
have hi := leqnn i.
have hU : forall y, U y -> norm_domain_interior N U y.
  exact: (inner_open_norm_domain (whitney_union_open hA)).
have hzq : has_norm_higher_differential N ev ZN U (P (xi x)) i x (DP (P (xi x)) i x).
  apply: (norm_higher_differential_open_restriction hN hNY hZ (P (xi x)) (fun _ _=>I) hU hx
    (DP (P (xi x)) i x)).1.
  exact: hDPd.
have degree : (polynomial_degree (P (xi x)) < i)%N.
  exact: hdeg (inner_nearest_member_law (hxi x)).
have zero_DP : DP (P (xi x)) i x=0.
  apply: (continuous_multilinear_extensional (hZ i))=>u.
  by rewrite hDP (@polynomial_taylor_coefficient_above_degree R (@pchar_num R) _ _ _ i x degree)
    !linear0 ?sform_zeroE.
have hsummand : forall s, exists D : forall j, X->Z j, S s -> forall j, (j<=i)%N -> forall y,
    has_norm_higher_differential N ev ZN (fun _=>True)
      (whitney_difference_summand P xi v (P (xi x)) s) j y (D j y).
  move=>s; case: (pselect (S s))=>[hs|hs].
  - have [D [hD _]] := norm_class_higher_fields hN hNY hZ
      (whitney_difference_summand_class hNY hZ hW P xi hfamily (P (xi x)) hs i).
    by exists D=>_ j hj y; exact: (hD j hj y I).
  - by exists (fun _ _=>0).
have [Dsum hDsum] := choice hsummand.
have hdiff := whitney_derivative_difference_sum hNY hZ hW hA hS hx hz hzq
  (D:=fun s y=>Dsum s i y) (fun s hs y=>hDsum s hs i hi y).
rewrite zero_DP subr0 in hdiff.
rewrite hdiff.
set fs := whitney_overlap_fset A S x.
set c := rho/t x*@whitney_sum_constant R k V i.
have hZNi := continuous_multilinear_norm_is_norm hNY (@hZ i).
have hc0 : 0<=c.
  apply: mulr_ge0; last exact: (@whitney_sum_constant_nonnegative R k V hV0 i).
  exact: divr_ge0 hrho (real_seminorm_nonnegative hN.1 _).
have hseq : forall (r : seq X) (F : X->Z i), @ZN i (\sum_(s <- r) F s)<=\sum_(s <- r) @ZN i (F s).
  move=>r F; elim: r=>[|s r ih]; first by rewrite !big_nil (real_seminorm_zero hZNi.1).
  rewrite !big_cons; apply: le_trans (real_seminorm_triangle hZNi.1 _ _) _.
  exact: lerD (lexx _) ih.
have hterm : forall s, s \in fs -> @ZN i (Dsum s i x)<=c.
  move=>s hs.
  have hsx : Sx x s.
    move: hs; rewrite /fs /whitney_overlap_fset in_fset_set; last exact: (partition_ball_overlap_finite hS hx).
    exact: set_mem.
  exact: (isakov_2_whitney_summand_above_degree ha hx hxa hsx hrho hmod (hDsum s hsx.1 i hi x)).
have hcard : (#|` fs|)%:R<=(129 : R)^+m := partition_ball_overlap_bound hS hx.
apply: (le_trans (hseq (enum_fset fs) (fun s=>Dsum s i x)) _).
have hbound : \sum_(s <- fs) @ZN i (Dsum s i x)<=(#|` fs|)%:R*c.
  rewrite card_fset_sum1 natr_sum mulr_suml big_seq [X in _<=X]big_seq.
  apply: ler_sum=>s hs; rewrite mul1r; exact: hterm.
have hfinal : (#|` fs|)%:R*c<=129^+m*c := ler_wpM2r hc0 hcard.
have heq : 129^+m*c=@whitney_nearest_constant R m k V i*rho/t x.
  by rewrite /whitney_nearest_constant /c; ring.
rewrite -heq; exact: (le_trans hbound hfinal).
Qed.

End HolderWhitneyHigherEstimate.
