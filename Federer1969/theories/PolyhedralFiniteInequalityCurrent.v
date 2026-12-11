(** Federer (1969), 4.1.32, p. 393: E^m restricted
    to every compact finite-linear-inequality W in R^m belongs
    to the integral polyhedral class with exact index W. Follow
    the printed inference: an enclosing rectangle, then finitely
    many original halfspace cuts. The published erratum, p. 7,
    corrects book p. 392 line 14 and p. 393 line 25 to R^m.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces SmoothCompactSet
  PolyhedralCurrentAlgebra PolyhedralConvexCellDefinitions
  PolyhedralFiniteHalfspaces PolyhedralFiniteEuclideanCuts
  OrientedRectangleDomain ScalarSegmentFactors ScalarRectangleBox
  ScalarRectangleBoxCoordinates ScalarRectangleBoxMeasurable
  CompactEuclideanEnclosingRectangle PolyhedralRectangleCompactIndex
  EuclideanCharacteristicRestriction EuclideanRestrictionLaws
  EuclideanRestrictedCompactSupport CurrentSupportExtensionality
  EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_region_compact_index]: the exact
    original compact W in the fifth proposition, Federer
    4.1.32, p. 393. The carrier is W, including W empty. *)
Definition polyhedral_region_compact_index (R:realType) m
    (W:set (R_n R m))
    (hW:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R m))) W):
  smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m))
    (fun _=>True):=
  @Build_smooth_compact_set R (R_n R m)
    (inner_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R m))
    (fun _=>True) W (fun _ _=>Logic.I) hW.

(** Source for [integral_polyhedral_finite_inequality_current]:
    E^m restricted W lies in P^integer_(m,W)(R^m) for every
    original compact finite-inequality region, exactly the fifth
    proposition of Federer 4.1.32, p. 393. The proof retains
    every measurability witness, the empty region and dimension zero. *)
Theorem integral_polyhedral_finite_inequality_current (R:realType)
    (h2:(1+1:R)!=0) m (W:set (R_n R m))
    (hRegion:@is_compact_polyhedral_region R m W)
    (hW:measure_measurable (@euclidean_lebesgue_measure R m) W):
  @integral_polyhedral_current_class R h2 m m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
      (inner_norm (@euclidean_inner_productP R m)) x)
    (@polyhedral_region_compact_index R m W hRegion.1)
    (@euclidean_fundamental_restricted_current R h2 m W hW).
Proof.
have[r [hr hBound]]:=@compact_euclidean_strict_coordinate_bound R m W hRegion.1.
have[f [hDimension [hOrder hEndpoints]]]:=
  @scalar_enclosing_rectangle_parameters R m r hr.
subst m.
pose d:=oriented_rectangle_dimension (@scalar_segment_factors R f).
pose X:=R_n R d.
pose NX:=inner_norm (@euclidean_inner_productP R d).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R d).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose Box:=@scalar_rectangle_box R f.
pose hBox:=@scalar_rectangle_box_measurable R f.
pose K:=@scalar_rectangle_closed_index R f.
have hInitial:=@integral_polyhedral_euclidean_rectangle_fixed R h2 f hOrder.
have[q [a [c hDescription]]]:=hRegion.2.
pose H:=@polyhedral_finite_halfspaces R d q a c.
pose hH:=@polyhedral_finite_halfspaces_measurable R d q a c.
pose hBoxH:=measure_measurable_intersection (@euclidean_lebesgue_is_measure R d)
  hBox hH.
have hCuts:=@integral_polyhedral_finite_euclidean_cuts R h2 d q
  a c Box hBox K hInitial.
have hSet:(Box `&` H)=W.
  apply/seteqP;split=>x hx.
  - exact:(hDescription x).2 hx.2.
  - split;last exact:(hDescription x).1 hx.
    apply:(@scalar_rectangle_box_coordinates R f x).2=>i.
    by rewrite hEndpoints;exact:hBound x hx i.
have hCurrent:=@euclidean_restricted_current_set_congruence R h2 d
  (Box `&` H) W hBoxH hW hSet.
rewrite hCurrent in hCuts.
have hIndex:smooth_compact_carrier
    (@polyhedral_finite_halfspace_index R d q K a c)
    `<=` smooth_compact_carrier
    (@polyhedral_region_compact_index R d W hRegion.1).
  move=>x hx;exact:(hDescription x).2 hx.2.
exact:(@integral_polyhedral_current_monotone R h2 d d Full hFull
  _ _ hIndex _ hCuts).
Qed.

(** Source for [real_polyhedral_finite_inequality_current]: the
    corresponding real polyhedral assertion required in the
    final paragraph of Federer 4.1.32, p. 393. The stronger
    integral assertion supplies the original real-span membership. *)
Theorem real_polyhedral_finite_inequality_current (R:realType)
    (h2:(1+1:R)!=0) m (W:set (R_n R m))
    (hRegion:@is_compact_polyhedral_region R m W)
    (hW:measure_measurable (@euclidean_lebesgue_measure R m) W):
  @polyhedral_current_subspace R h2 m m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
      (inner_norm (@euclidean_inner_productP R m)) x)
    (@polyhedral_region_compact_index R m W hRegion.1)
    (@euclidean_fundamental_restricted_current R h2 m W hW).
Proof.
apply:integral_polyhedral_current_is_polyhedral.
exact:integral_polyhedral_finite_inequality_current.
Qed.

(** Source for [polyhedral_finite_inequality_region_current]: Federer
    4.1.32, p. 393, fifth proposition and final paragraph. Compactness
    supplies measurability of W. Its Euclidean characteristic current
    belongs to the integral and real classes at W itself. *)
Corollary polyhedral_finite_inequality_region_current (R:realType)
    (h2:(1+1:R)!=0) m (W:set (R_n R m))
    (hRegion:@is_compact_polyhedral_region R m W):
  let hFull:=fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
    (inner_norm (@euclidean_inner_productP R m)) x in
  let K:=@polyhedral_region_compact_index R m W hRegion.1 in
  let T:=@euclidean_fundamental_restricted_current R h2 m W
    (@compact_euclidean_region_measurable R m W hRegion.1) in
  smooth_compact_carrier K=W /\
  @integral_polyhedral_current_class R h2 m m (fun _=>True) hFull K T /\
  @polyhedral_current_subspace R h2 m m (fun _=>True) hFull K T.
Proof.
split;first reflexivity.
split.
- exact:(@integral_polyhedral_finite_inequality_current R h2 m W hRegion _).
- exact:(@real_polyhedral_finite_inequality_current R h2 m W hRegion _).
Qed.

(** Source for [empty_finite_inequality_region_current]: the empty region
    in the fifth proposition of Federer 4.1.32, p. 393. The single
    inequality 0 <= -1 defines it in every dimension, including zero.
    The support of its restricted Euclidean current is empty by 4.1.8. *)
Corollary empty_finite_inequality_region_current (R:realType)
    (h2:(1+1:R)!=0) m:
  @is_compact_polyhedral_region R m set0 /\
  @euclidean_fundamental_restricted_current R h2 m set0
    (@compact_euclidean_region_measurable R m set0 compact0)=0.
Proof.
split.
- split;first exact:compact0.
  exists 1%N,(fun _:'I_1=>(0:Hom (R_n R m) R^o)),(fun _:'I_1=>(-1:R)).
  move=>x;split;first by move=>[].
  move=>h;by have:=h ord0;rewrite hom_zeroE Num.Theory.ler0N1.
- apply:(@current_empty_support_iff_zero R h2 m m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
      (inner_norm (@euclidean_inner_productP R m)) x) _).1.
  exact:(@compact_euclidean_restricted_support R h2 m set0 _ compact0).
Qed.
