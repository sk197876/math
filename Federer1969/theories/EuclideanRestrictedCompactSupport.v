(** Federer (1969), 4.1.32, p. 393: the
    current E^m restricted to the original compact
    W is supported in W and hence compactly
    supported. The actual integral action of 4.1.8,
    p. 362, proves the support assertion directly.
    No full-dimensionality or nonempty-W premise is
    needed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import LatticeL1ApproximationLaws
  Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers AlternatingForms AlternatingPairing PairingLinear CurrentSpaces CurrentSupportGeometry
  SmoothFunctionSupport SmoothCompactSet EuclideanLebesgueDimensions
  EuclideanCharacteristicRestriction EuclideanDistributionMeasureContext
  TopologicalBorel MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_euclidean_region_measurable]:
    every original compact W in R^m is
    Lebesgue measurable, supporting the fifth proposition
    of 4.1.32, p. 393. Apply the
    already proved equality of the Euclidean norm
    and Lebesgue Borel topologies. *)
Theorem compact_euclidean_region_measurable (R:realType) m
    (W:set (R_n R m)):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) W->
  measure_measurable (@euclidean_lebesgue_measure R m) W.
Proof.
move=>hW;apply:euclidean_distribution_measure_borel;apply:closed_borel_set.
exact:compact_closed (@metric_hausdorff R
  (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))) hW.
Qed.

(** Source for [compact_euclidean_restricted_support]: the
    actual E^m restricted to compact W is
    carried by W, the original source compactness
    behind oriented convex cells in 4.1.32,
    p. 393. Every measurability witness is allowed. *)
Theorem compact_euclidean_restricted_support (R:realType) (h2:(1+1:R)!=0) m
    (W:set (R_n R m))
    (hW:measure_measurable (@euclidean_lebesgue_measure R m) W)
    (hCompact:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R m))) W):
  @current_support R h2 m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
      (inner_norm (@euclidean_inner_productP R m)) x) m
    (@euclidean_fundamental_restricted_current R h2 m W hW) `<=` W.
Proof.
pose X:=R_n R m.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose T:=@euclidean_fundamental_restricted_current R h2 m W hW.
pose K:=@Build_smooth_compact_set R X NX hNX Full W (fun x hx=>I) hCompact.
apply:(@current_support_compact_criterion R h2 m m Full hFull K T).2=>phi hPhi.
have hActual:=@euclidean_fundamental_restricted_action R h2 m W hW phi.
pose F:=fun x:X=>pairing (e_lambda (@coordinate_basis R m) (ord_tuple m))
  (@current_test_value R h2 m Full hFull m phi x).
have hZero x:W x->@current_test_value R h2 m Full hFull m phi x=0.
  move=>hx;apply:contrapT=>hNonzero.
  have hTestSupport:=@smooth_function_nonzero_in_support R X (A_m X R^o m)
    NX hNX Full (@current_test_space R h2 m Full hFull m)
    (@current_test_value R h2 m Full hFull m) phi x I hNonzero.
  exact:(hPhi x hTestSupport).2 hx.
have hOn:forall x,W x->(0:R)=F x.
  move=>x hx;by rewrite /F (hZero x hx) -pairing_rightE linear0.
have hZeroSubset:=(@real_subset_integral_total R X (@euclidean_lebesgue_measure R m)
  W F (fun _=>0) 0%E hOn (fun x hx=>erefl 0)).2
  (@real_total_zero_integral R X (@euclidean_lebesgue_measure R m)
    (@euclidean_lebesgue_is_measure R m)).
exact:EFin_inj (measure_integral_unique hActual hZeroSubset).
Qed.

(** Source for [compact_euclidean_restricted_current_compact]:
    the source current of the original affine
    convex cell is compactly supported, supporting
    4.1.32, p. 393. The same W
    is its containing compact index. *)
Theorem compact_euclidean_restricted_current_compact (R:realType)
    (h2:(1+1:R)!=0) m (W:set (R_n R m))
    (hW:measure_measurable (@euclidean_lebesgue_measure R m) W)
    (hCompact:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R m))) W):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (@current_support R h2 m (fun _=>True)
      (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
        (inner_norm (@euclidean_inner_productP R m)) x) m
      (@euclidean_fundamental_restricted_current R h2 m W hW)).
Proof.
pose K:=@Build_smooth_compact_set R (R_n R m)
  (inner_norm (@euclidean_inner_productP R m))
  (inner_norm_real_norm (@euclidean_inner_productP R m)) (fun _=>True)
  W (fun x hx=>I) hCompact.
apply:(@current_support_compact_bound R h2 m m (fun _=>True)
  (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
    (inner_norm (@euclidean_inner_productP R m)) x) K
  (@euclidean_fundamental_restricted_current R h2 m W hW)).
exact:compact_euclidean_restricted_support.
Qed.
