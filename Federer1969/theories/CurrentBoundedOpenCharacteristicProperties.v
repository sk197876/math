(** Federer (1969), 4.1.31, p.391:
    the Euclidean characteristic top current
    of the original bounded nonempty open
    set is flat, compactly supported and
    nonzero. All three properties follow
    from the actual earlier characteristic
    current, without a perimeter or normality
    premise. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  EuclideanCharacteristicCurrent EuclideanLebesgueDimensions MeasureUP
  FlatCurrentsUP CurrentLipschitzCompactImage CurrentBoundedCharacteristicFlat
  CurrentCharacteristicOpenNonzero EuclideanNormBoundedClosureCompact
  CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [bounded_open_characteristic_current_properties]:
    the original inputs to compact
    top-degree vanishing in 4.1.31,
    p.391. Compactness is already a
    consequence of membership in the
    original flat union. The original
    open set need not be connected. *)
Theorem bounded_open_characteristic_current_properties
    (R:realType) (h2:(1+1:R)!=0) n (A:set (R_n R n))
    (hA:measure_measurable (@euclidean_lebesgue_measure R n) A)
    (hOpen:@open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) A)
    (hBound:@metric_set_bounded R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) A)
    (hNonempty:exists x,A x):
  @is_flat_current R h2 n n (fun _=>True)
    (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) x)
    (@euclidean_characteristic_current R h2 n A hA) /\
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n (fun _=>True)
      (fun x (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) n
      (@euclidean_characteristic_current R h2 n A hA)) /\
  @euclidean_characteristic_current R h2 n A hA<>0.
Proof.
have hBoundInner:=@euclidean_norm_metric_bounded_inner R n A hBound.
have hFlat:=@current_bounded_characteristic_flat R h2 n A hA hBoundInner.
split;first exact:hFlat.
split.
- have [K hK]:=hFlat.
  exact:(@flat_supported_current_compact R h2 n n (fun _=>True)
    (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) x) K
    (@euclidean_characteristic_current R h2 n A hA) hK).
- exact:(@current_characteristic_open_nonzero R h2 n A hA hOpen hNonempty).
Qed.
