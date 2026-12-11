(** Federer (1969), 4.1.28, p. 385:
    compact measurable parameter sets have the actual
    Omega representative and open-source flat Euclidean
    restriction already obtained in 4.1.26. This
    adapter retains every point value, including empty
    compacts and dimension zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers CurrentDomain CurrentSpaces
  SmoothCompactSet EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  MeasureUP CharacteristicFunctionUP CharacteristicFunctionSealed
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  CurrentCharacteristicSupportClosure CurrentBoundedCharacteristicCurrent
  CurrentBoundedCharacteristicFlat CurrentFlatSupportNeighbourhoodRestriction
  CurrentOpenRestriction FlatCurrentsUP CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCharacteristicField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable Z : set X.
Hypothesis hZ : forall x, Z x -> norm_domain_interior NX Z x.
Variable A : smooth_compact_set hNX Z.
Hypothesis hA : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier A).
Local Notation Cell := (@euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA).

(** Source for [euclidean_compact_characteristic_support]:
    the support bound used to restrict compact
    source charts in 4.1.28, p. 385.
    Compactness discharges the closure in the preceding
    general measurable characteristic-current support law. *)
Theorem euclidean_compact_characteristic_support :
  @current_support R h2 m Full hFull m Cell `<=` smooth_compact_carrier A.
Proof.
have hClosed := compact_closed (@metric_hausdorff R (real_norm_metric_space hNX))
  (smooth_compact_is_compact A).
have h := @euclidean_characteristic_current_support_closure R h2 m
  (smooth_compact_carrier A) hA.
by rewrite -((@closure_id (real_norm_metric_space hNX) (smooth_compact_carrier A)).1 hClosed) in h.
Qed.

(** Source for [euclidean_compact_characteristic_open_flat]:
    the actual characteristic current on the original
    open parameter source is flat, with no
    normality or finite-perimeter premise, supporting
    4.1.28, p. 385. *)
Theorem euclidean_compact_characteristic_open_flat :
  @is_flat_current R h2 m m Z hZ
    (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA).
Proof.
have hFlat := @current_bounded_characteristic_flat R h2 m
  (smooth_compact_carrier A) hA (@euclidean_smooth_compact_bounded R m Z A).
have hSupport : @current_support R h2 m Full hFull m Cell `<=` Z :=
  subset_trans euclidean_compact_characteristic_support (smooth_compact_in_domain A).
exact: (@flat_current_support_neighbourhood_restriction R h2 m m Full Z
  hFull hZ (fun _ _ => Logic.I) Cell hFlat hSupport).1.
Qed.

(** Source for [euclidean_compact_characteristic_field_exists]:
    literal all-point ambient values of the original
    compact characteristic field, supporting the support
    trimming and first-action limit in 4.1.28,
    p. 385. Neither an almost-equality substitute
    nor a chosen total differential is introduced. *)
Theorem euclidean_compact_characteristic_field_exists :
  exists xi : @compact_summable_multivector_space R h2 m m Full hFull,
    (forall x, @compact_summable_multivector_ambient_value R h2 m m Full hFull xi x=
      (@CharacteristicFunction.value R X (smooth_compact_carrier A) x)*:
        e_lambda (@coordinate_basis R m) (ord_tuple m)) /\
    @compact_summable_multivector_current R h2 m m Full hFull xi=Cell.
Proof.
have [xi [hValues [hCurrent _]]] := @current_bounded_characteristic_current_exists
  R h2 m (smooth_compact_carrier A) hA (@euclidean_smooth_compact_bounded R m Z A).
exists xi; split; last exact: hCurrent.
move=> x.
pose xF := @exist X (fun z => z \in (Full : set X)) x (mem_set (Logic.I : Full x)).
have h := @compact_summable_multivector_ambient_inside R h2 m m Full hFull xi xF.
change (@compact_summable_multivector_ambient_value R h2 m m Full hFull xi x=
  @compact_summable_multivector_value R h2 m m Full hFull xi xF) in h.
rewrite h (@hValues xF); by [].
Qed.
End CompactCharacteristicField.
