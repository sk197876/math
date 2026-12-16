(** Federer (1959), 4.8(5), pp. 434 and 437. Continuity of the
    nearest point gives continuity of both derivative fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP
  HilbertFormCompactness NormMetric NormDifferentialUP NormDifferentialLocal NormClassOneUP
  NormClassZeroArithmetic NormRegularity NormRegularityOperations NormBoundedLinearTopology InnerNormalizationSmooth
  InnerNormalization InnerNormTopologyAdapters WhitneyNearestCenters.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity ReachDefinition DistanceLipschitz.
From Federer1959 Require Import NearestDistanceSquareDifferential NearestDistanceGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DistanceClassOne.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation S := (real_norm_metric_space NX).
Local Notation NR := (fun t : R^o=>`|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).
Local Notation cov := (@federer1959_distance_gradient_covector R n).
Local Notation grad := (@federer1959_distance_gradient R n).
Local Notation d A x := (fine (@federer1959_distance R n A x)).

Lemma federer1959_displacement_class_zero (A G : set E) :
  closed A -> A !=set0 -> open (G : set S) -> G `<=` unp A ->
  norm_class_zero N N G (fun x=>x-npp A x).
Proof.
move=> hc hA hG hGU x hx.
split; first exact: (norm_domain_interior_neighbourhood NX G x).2 (open_nbhs_nbhs (conj hG hx)).
move=> e he.
have hHalf : 0<e/2 by rewrite divr_gt0 ?ltr0n.
have [r [hr hClose]] := @federer1959_4_8_4_nearest_point_continuous_at R n A x hc hA (hGU x hx) _ hHalf.
exists (Num.min r (e/2)); split; first by rewrite lt_min hr hHalf.
move=> u hu; rewrite lt_min=> /andP [hrU heU].
pose y : E := x+u.
have hxy : y-x=u by rewrite /y [x+u]addrC addrK.
have hNear : mdist (x:E) y<r.
  by change (N (x-y)<r); rewrite (real_seminorm_subtract NX.1) hxy.
have hDelta : N (npp A x-npp A y)<e/2 := hClose y (hGU y hu) hNear.
have hId : y-npp A y-(x-npp A x)=u+(npp A x-npp A y).
  by rewrite -hxy opprB [npp A x-x]addrC addrACA [-npp A y+npp A x]addrC.
rewrite hId.
apply: le_lt_trans (inner_norm_triangle hP _ _) _.
lra.
Qed.

Lemma federer1959_gradient_covector_field_continuity (G : set E) (W : E -> X) :
  norm_class_zero N N G W -> norm_field_continuous N NR G (fun x=>cov (W x)).
Proof.
move=> hW x hx e he.
have [r [hr hB]] := (hW x hx).2 e he.
exists r; split=> // u hu hU v.
change (`|cov (W (x+u)) v-cov (W x) v|<=e*N v).
rewrite !federer1959_distance_gradient_covectorE -(bilBl (inner_bilinear hP)).
exact: le_trans (inner_cauchy hP _ _) (ler_wpM2r (inner_norm_nonnegative hP v) (ltW (hB u hu hU))).
Qed.

Lemma federer1959_distance_interior_domain (A : set E) (z : E) :
  norm_domain_interior N (unp A) z <-> interior (unp A : set S) z.
Proof. exact: norm_domain_interior_neighbourhood NX _ _. Qed.

Theorem federer1959_4_8_5_square_class_one (A : set E) :
  closed A -> A !=set0 ->
  is_norm_class_one_field N NR (interior (unp A : set S))
    (fun z=>(d A z)^+2) (fun z=>2*:cov (z-npp A z)).
Proof.
move=> hC hA.
pose U := interior (unp A : set S).
have hOpen : open U := open_interior _.
have hIncl : U `<=` unp A by move=> z hz; exact: interior_subset hz.
have hD x (hx : U x) : has_norm_differential N NR U
    (fun z=>(d A z)^+2) x (2*:cov (x-npp A x)).
  have hi := (federer1959_distance_interior_domain A x).2 hx.
  have hiU := (norm_domain_interior_neighbourhood NX U x).2 (open_nbhs_nbhs (conj hOpen hx)).
  exact: (norm_differential_restrict hIncl hiU (federer1959_4_8_5_distance_square_differential hC hA hi)).
constructor.
- move=> x hx; have hd := hD x hx; split.
  + exact: norm_differential_interior hd.
  + exact (@norm_differential_continuous_at R X R^o N NR hR U _ _ _ hd).
- exact: hD.
- have hW := federer1959_displacement_class_zero hC hA hOpen hIncl.
  have hs := norm_class_zero_scale NX 2 hW.
  have hEv : (fun z : E=>cov (2*:(z-npp A z)))=(fun z : E=>2*:cov (z-npp A z)).
    apply: funext=> z; apply: hom_ext=> v.
    by rewrite hom_scaleE !federer1959_distance_gradient_covectorE (bilZl (inner_bilinear hP)).
  by rewrite -hEv; exact: federer1959_gradient_covector_field_continuity hs.
Qed.

Theorem federer1959_4_8_5_distance_class_one (A : set E) :
  closed A -> A !=set0 ->
  is_norm_class_one_field N NR
    (interior (unp A : set S) `&` [set z | 0<d A z])
    (fun z=>d A z) (fun z=>cov (grad A z)).
Proof.
move=> hC hA.
pose U := interior (unp A : set S).
pose G := U `&` [set z | 0<d A z].
have hIncl : U `<=` unp A by move=> z hz; exact: interior_subset hz.
have hOpen : open (G : set S).
  apply: openI (open_interior _) _.
  rewrite openE=> x hx.
  apply: (metricType_numDomainType.nbhs_mdistP (x:S) _).2.
  exists (d A x)=> // z hz.
  have hDist := @federer1959_4_8_1_distance_lipschitz R n A hC hA x z.
  have hLe := le_trans (ler_norm _) hDist.
  change (is_true (N (x-z)<d A x)) in hz.
  change (is_true (0<d A x)) in hx.
  change (is_true (0<d A z)).
  lra.
have hGU : G `<=` unp A by move=> z hz; exact: hIncl z hz.1.
have hD (x : E) (hx : G x) : has_norm_differential N NR G (fun z=>d A z) x (cov (grad A x)).
  have hi := (federer1959_distance_interior_domain A x).2 hx.1.
  have hG := (norm_domain_interior_neighbourhood NX G x).2 (open_nbhs_nbhs (conj hOpen hx)).
  exact: (norm_differential_restrict (fun z (hz : G z)=>conj (hGU z hz) hz.2) hG
    (federer1959_4_8_5_distance_differential hC hA hi hx.2)).
constructor.
- move=> x hx; have hd := hD x hx; split.
  + exact: norm_differential_interior hd.
  + exact (@norm_differential_continuous_at R X R^o N NR hR G _ _ _ hd).
- exact: hD.
- have hW := federer1959_displacement_class_zero hC hA hOpen hGU.
  have hNorm z (hz : G z) : N (z-npp A z)=d A z.
    have hNear := (federer1959_nearest_point_specification (hGU z hz)).1.
    by rewrite ((federer1959_distance_nearest z (inner_nearest_member_law hNear)).2 hNear).
  have hNonzero z (hz : G z) : z-npp A z != 0.
    have hp : 0<d A z := hz.2.
    by rewrite -(inner_norm_eq0 hP) (hNorm z hz) (gt_eqF hp).
  have hC0 := (norm_class_zeroP NX NX G (fun z=>z-npp A z)).2 hW.
  have hN0 := inner_normalize_norm_class hC0 hNonzero.
  apply: federer1959_gradient_covector_field_continuity.
  apply/(norm_class_zeroP NX NX).
  apply: (@norm_class_domain_agreement R X X N N NX NX G
    (fun z=>inner_normalize hP (z-npp A z)) (grad A) 0%N _ hN0)=> z hz.
  by rewrite /inner_normalize /federer1959_distance_gradient (hNorm z hz).
Qed.
Lemma federer1959_positive_distance_not_member (A : set E) (x : E) :
  closed A -> A !=set0 -> (0<d A x <-> ~A x).
Proof.
move=> hc hA; split.
- move=> hp hx.
  have hN : is_inner_nearest hP x A x.
    constructor=> // z hz; by rewrite subrr inner_norm0 inner_norm_nonnegative.
  have h0 := (@federer1959_distance_nearest R n A x x hx).2 hN.
  by move: hp; rewrite h0 subrr inner_norm0 ltxx.
- move=> hNot.
  have [y hNear] := @whitney_nearest_point_exists R n A hc hA x.
  have hy := inner_nearest_member_law hNear.
  have hD := (@federer1959_distance_nearest R n A x y hy).2 hNear.
  suff hNe : x-y != 0.
    by rewrite hD /= lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
  apply/eqP=> h0; apply: hNot.
  have he : x=y by apply/eqP; rewrite -subr_eq0 h0 eqxx.
  by rewrite he.
Qed.

Theorem federer1959_4_8_5_distance_class_one_off_set (A : set E) :
  closed A -> A !=set0 ->
  is_norm_class_one_field N NR (interior (unp A `\` A : set S))
    (fun z=>d A z) (fun z=>cov (grad A z)).
Proof.
move=> hc hA.
have hOpen : open (~` A : set S) := closed_openC ((inner_norm_closedP hP A).1 hc).
have he : interior (unp A `\` A : set S) =
    interior (unp A : set S) `&` [set z | 0<d A z].
  apply/seteqP; split=> x hx.
  - have hX : (unp A `\` A) x := interior_subset hx.
    split; last exact: (federer1959_positive_distance_not_member x hc hA).2 hX.2.
    apply: (@filterS S (nbhs x) (nbhs_filter x) _ _ _ hx).
    by move=> y hy; exact: hy.1.
  - have hX := (federer1959_positive_distance_not_member x hc hA).1 hx.2.
    exact: (@filterI S (nbhs x) (nbhs_filter x) _ _ hx.1 (open_nbhs_nbhs (conj hOpen hX))).
rewrite he; exact: federer1959_4_8_5_distance_class_one hc hA.
Qed.
End DistanceClassOne.
