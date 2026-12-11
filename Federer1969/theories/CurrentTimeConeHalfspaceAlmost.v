(** Federer (1969), 4.1.32, p. 393: the affine
    homotopy from a cutting point v to identity preserves the
    closed halfspace and its strict complement at positive time.
    Consequently its inverse halfspace agrees almost everywhere,
    for the actual old time-product variation, with the spatial
    halfspace. The single exceptional time zero is proved null.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom InnerConvex HalfspaceCutConeGeometry RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanCartesianMap CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentCartesianDomain
  CurrentCartesianDomainMapsSealed CurrentCartesianDomainMapsLaws
  CurrentCartesianProductSealed CurrentCartesianMeasureSealed
  CurrentCartesianMeasureRadon CurrentCartesianMeasureAlmost
  CurrentJoinDomain CurrentJoinTimeRepresentation CurrentJoinTimeProductRepresentation
  CurrentJoinTimePositive CurrentConeHomotopySealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_time_cone_halfspace_almost]: the two
    containments with 0<t<1 in the printed halfspace proof,
    Federer 4.1.32, p. 393, imply this exact almost-everywhere
    equality of restricting loci. The result also holds at t= 1;
    it does not assert preservation of the strict side at t=0. *)
Theorem current_time_cone_halfspace_almost (R:realType) (h2:(1+1:R)!=0)
    n j (a:Hom (R_n R n) R^o) (c:R) (v:R_n R n)
    (hv:a v=c)
    (T:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j)
    (hT:@is_integration_representable_current R h2 n j (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T)
    (hP:@is_integration_representable_current R h2 (1+n)%N (1+j)%N
      (@euclidean_cartesian_set R 1%N n (fun _=>True) (fun _=>True))
      (@current_cartesian_domain_open R 1%N n (fun _=>True) (fun _=>True)
        (fun (t:R_n R 1%N) (_:True)=>@norm_full_domain_interior R (R_n R 1%N)
          (inner_norm (@euclidean_inner_productP R 1%N)) t)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x))
      (@CartesianCurrentProduct.value R h2 1%N n 1%N j
        (fun _=>True) (fun _=>True)
        (fun (t:R_n R 1%N) (_:True)=>@norm_full_domain_interior R (R_n R 1%N)
          (inner_norm (@euclidean_inner_productP R 1%N)) t)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x)
        (@current_join_time_segment R h2) T)):
  measure_almost_everywhere
    (@NormalisedCurrent.measure R h2 (1+n)%N (1+j)%N
      (@euclidean_cartesian_set R 1%N n (fun _=>True) (fun _=>True))
      (@current_cartesian_domain_open R 1%N n (fun _=>True) (fun _=>True)
        (fun (t:R_n R 1%N) (_:True)=>@norm_full_domain_interior R (R_n R 1%N)
          (inner_norm (@euclidean_inner_productP R 1%N)) t)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x))
      (@CartesianCurrentProduct.value R h2 1%N n 1%N j
        (fun _=>True) (fun _=>True)
        (fun (t:R_n R 1%N) (_:True)=>@norm_full_domain_interior R (R_n R 1%N)
          (inner_norm (@euclidean_inner_productP R 1%N)) t)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x)
        (@current_join_time_segment R h2) T) hP)
    [set z|a (@CurrentConeHomotopy.value R n v (set_val z))<=c <->
      a (@euclidean_last_block_map R 1%N n (set_val z))<=c].
Proof.
pose Full:set (R_n R n):=fun _=>True.
pose Time:set (R_n R 1%N):=fun _=>True.
pose hFull:=fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n)) x.
pose hTime:=fun (t:R_n R 1%N) (_:True)=>@norm_full_domain_interior R (R_n R 1%N)
  (inner_norm (@euclidean_inner_productP R 1%N)) t.
pose hI:=@current_join_time_representable R h2.
pose alpha:=@NormalisedCurrent.measure R h2 1%N 1%N Time hTime
  (@current_join_time_segment R h2) hI.
pose beta:=@NormalisedCurrent.measure R h2 n j Full hFull T hT.
pose hAlpha:=distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 1%N 1%N Time hTime
    (@current_join_time_segment R h2) hI)).
pose hBeta:=distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n j Full hFull T hT)).
pose lambda:=@CartesianCurrentMeasure.value R 1%N n Time Full alpha beta hAlpha hBeta.
pose hLambda:=@current_cartesian_measure_is_measure R 1%N n
  Time Full alpha beta hAlpha hBeta.
rewrite (@current_join_time_product_variation R h2 n j Full hFull T hT hP).
have hTimePositive:=@current_cartesian_measure_first_almost R 1%N n
  Time Full alpha beta hAlpha hBeta
  [set t|0<@euclidean_one_project R (set_val t)<=1]
  (@current_join_time_positive_conull R h2).
apply:(@measure_almost_everywhere_mono R _ lambda hLambda _ _ _ hTimePositive)=>z hz.
pose D:=@CartesianCurrentDomain.split R 1%N n Time Full.
pose t:=@euclidean_one_project R (set_val (D z).1).
pose x:=set_val (D z).2.
have hPoint:set_val z=@euclidean_block_join R 1%N n (@euclidean_one_embed R t,x).
  rewrite /t /x euclidean_one_projectK
    -(@current_cartesian_domain_join_value R 1%N n Time Full (D z)).
  by rewrite current_cartesian_domain_split_join.
have hLast:@euclidean_last_block_map R 1%N n (set_val z)=x.
  exact:esym (((@CartesianCurrentDomain.laws R 1%N n Time Full).2 z).2).
have ht0:0<t:=(andP hz).1.
have ht1:t<=1:=(andP hz).2.
have hCone:@CurrentConeHomotopy.value R n v (set_val z)=(1-t)*:v+t*:x.
  by rewrite hPoint CurrentConeHomotopy.laws.
change ((a (@CurrentConeHomotopy.value R n v (set_val z))<=c) <->
  (a (@euclidean_last_block_map R 1%N n (set_val z))<=c)).
rewrite hCone hLast;split.
- move=>hSide; rewrite leNgt; apply/negP=>hOutside.
  have hConvex: is_inner_convex Full by move=>y w hy hw s hs0 hs1;exact:Logic.I.
  have hStrict:=(@halfspace_cut_cone_strict_side R (R_n R n) a c Full hConvex
    v x t Logic.I hv Logic.I hOutside ht0 ht1).2.
  by rewrite ltNge hSide in hStrict.
- move=>hSide;exact:(@halfspace_cut_cone_closed_side R (R_n R n) a c v x t
    hv hSide (ltW ht0) ht1).
Qed.
