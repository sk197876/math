(** Federer (1969), 4.1.29, p. 386: support on a compact Lipschitz
    neighbourhood retract gives the original compact index. This flat
    counterpart of the printed rectifiable-current equality follows from
    4.1.15, p. 373, and the support-neighbourhood localisation of 4.1.12.
    It is a supporting theorem; it does not replace the required equality
    for integer-rectifiable currents in 4.1.29. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  EuclideanSubmanifoldUP RetractionUP SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry FlatCurrentsUP FlatCurrentFinite
  CurrentFlatCompactMonotone CurrentFlatCompactIndexNeighbourhood
  CurrentFlatLipschitzRetraction LipschitzNeighbourhoodRetractUP
  LipschitzNeighbourhoodRetractBasic
  LipschitzNeighbourhoodRetractionContinuous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_flat_neighbourhood_retract_support]:
    the neighbourhood-retraction argument of 4.1.29, p. 386,
    applied to the preceding flat support equality of 4.1.15,
    p. 373. The initial flat index may extend outside the retraction
    domain. Localise it first and take its union with K. No mass,
    normality, nonempty-set or positive-degree hypothesis is added. *)
Theorem current_flat_neighbourhood_retract_support
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (hRetract : @is_metric_lipschitz_neighbourhood_retract R
      (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))
      U (smooth_compact_carrier K))
    (T : @current_space R h2 n U hU m) :
  (@is_flat_current R h2 n m U hU T /\
    @current_support R h2 n U hU m T `<=` smooth_compact_carrier K) <->
    @is_flat_current_supported_in R h2 n m U hU K T.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose MX := real_norm_metric_space hNX.
split.
- move=> [[J hJFlat] hSupport].
  have [W [r [hG hLip]]] := hRetract.
  have hKW : smooth_compact_carrier K `<=` W :=
    @metric_neighbourhood_retraction_contains R MX U
      (smooth_compact_carrier K) W r hG.
  have hUOpen : @open MX U.
    rewrite openE=> x hx.
    exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1
      (@hU x hx).
  have hWOpen : @open MX W.
    have [O [hO ->]] := @metric_neighbourhood_retraction_relative_open
      R MX U (smooth_compact_carrier K) W r hG.
    exact: openI hUOpen hO.
  have hW : forall x, W x -> norm_domain_interior NX W x.
    move=> x hx.
    exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).2
      (open_nbhs_nbhs (conj hWOpen hx)).
  have hSupportW : @current_support R h2 n U hU m T `<=` W.
    move=> x hx; exact: hKW x (hSupport x hx).
  have [L [hLW hLFlat]] := @flat_current_compact_index_neighbourhood
    R h2 n m U W hU hW J T hJFlat hSupportW.
  pose H := @smooth_compact_union R X NX hNX U L K.
  have hLH : smooth_compact_carrier L `<=` smooth_compact_carrier H.
    move=> x hx; change (smooth_compact_carrier L x \/
      smooth_compact_carrier K x); by left.
  have hKH : smooth_compact_carrier K `<=` smooth_compact_carrier H.
    move=> x hx; change (smooth_compact_carrier L x \/
      smooth_compact_carrier K x); by right.
  have hHW : smooth_compact_carrier H `<=` W.
    move=> x; change (smooth_compact_carrier L x \/
      smooth_compact_carrier K x -> W x).
    by case=> hx; [exact: hLW x hx | exact: hKW x hx].
  have hRetraction : @is_metric_retraction R MX
      (smooth_compact_carrier H) (smooth_compact_carrier K) r.
    exact: (@metric_neighbourhood_retraction_on_subset R MX U
      (smooth_compact_carrier K) W (smooth_compact_carrier H) r
      (conj hG hLip) hKH hHW).
  have hLipH : @is_metric_lipschitz R MX MX
      (smooth_compact_carrier H) r.
    exact: (@metric_lipschitz_on_subset R MX MX W
      (smooth_compact_carrier H) r hHW hLip).
  have hHFlat := @flat_current_compact_monotone R h2 n m U hU
    L H hLH T hLFlat.
  exact: ((@current_flat_retraction_localisation R h2 n m U hU
    H K r hRetraction hLipH T).1 (conj hHFlat hSupport)).
- move=> hK; split.
  + by exists K.
  + exact: (@flat_current_supported_support R h2 n m U hU K T hK).
Qed.

Arguments current_flat_neighbourhood_retract_support : clear implicits.
