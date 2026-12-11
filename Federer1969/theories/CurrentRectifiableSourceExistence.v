(** Federer (1969), 4.1.30, p. 387:
    construct the original Hausdorff-density current from
    its summable coefficient field, then restrict to U.
    The public actual density and zero-extension laws
    preserve the literal original test integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentSpaces SmoothCompactSet
  CurrentDensityUP CurrentDensityAction CurrentDensitySealed CurrentOpenRestriction
  CurrentOpenTotalDensityArithmetic
  CurrentSummableDensityLocal CurrentLipschitzHausdorffDensity HausdorffMeasure
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_source_exists]: existence of
    the actual H^m wedge xi current in
    4.1.30, p. 387, using 4.1.7,
    p. 356, and the old open restriction.
    Ambient H^m need not be locally finite. *)
Theorem current_rectifiable_source_exists (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m):
  @is_current_rectifiable_field R h2 n m U K xi->
  exists T:@current_space R h2 n U hU m,
    @is_current_rectifiable_source R h2 n m U hU xi T.
Proof.
move=>hXi.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose Full:=fun _:X=>True.
pose hFull:=fun (x:X) (_:True)=>norm_full_domain_interior NX x.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hBorel:=@current_area_hausdorff_measure_open_measurable R n m.
have[b hIntegral]:=current_rectifiable_field_summable hXi.
have hField:=@current_summable_density_locally_integrable R h2 n m H hH hBorel xi b
  (current_rectifiable_field_measurable hXi) hIntegral.
pose S:=@CurrentDensity.value R h2 n m H hH hBorel xi hField.
pose T:=@current_open_restriction R h2 n m U Full hU hFull (fun _ _=>Logic.I) S.
exists T.
exact: (@current_open_total_density_restriction R h2 n m U hU H xi S
  (@CurrentDensity.laws R h2 n m H hH hBorel xi hField)).
Qed.
