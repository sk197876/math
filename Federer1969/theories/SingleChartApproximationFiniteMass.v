(** Federer (1969), 4.1.28(3), p. 385:
    the original single-chart approximation hypothesis
    implies finite mass. Each compact unsigned source
    has finite Lebesgue mass, its globally Lipschitz
    image has finite mass by 4.1.14, p. 370,
    and one approximation at tolerance one suffices.
    Finite mass is a conclusion, not a new premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  SmoothCompactSet EuclideanLebesgueDimensions EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanTopCurrentMass MeasureUP
  CurrentSpaces CurrentOpenRestriction CurrentOpenRestrictionMass
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CompactCharacteristicCurrent EuclideanCompactLebesgueData
  LipschitzUP LipschitzBasic FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentNormalLipschitzMassBound
  RectifiableCurrentCharacterisationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_unsigned_source_image_finite_mass]:
    every defining chart in 4.1.28(3), p. 385,
    has finite image mass. No normality of the
    compact characteristic source or its image is
    required. Arbitrary input flat evidence merely types
    the existing actual image. *)
Theorem compact_unsigned_source_image_finite_mass
    (R : realType) (h2 : (1+1:R)!=0) m n
    (Z : set (R_n R m)) (U : set (R_n R n))
    (hZ : forall x, Z x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) Z x)
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (A : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) Z)
    (hA : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier A))
    (f : R_n R m -> R_n R n) (hImage : forall x, Z x -> U (f x))
    (hLip : @is_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) Z f)
    (hFlat : @is_flat_current R h2 m m Z hZ
      (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA)) :
  (@CurrentMass.value R h2 n m U hU
    (@CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU f hImage
      (@metric_lipschitz_is_local R
        (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
        (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) Z f hLip)
      (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA)
      hFlat)< +oo)%E.
Proof.
pose X := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose MX := real_norm_metric_space hNX.
pose MY := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
pose AFull := @Build_smooth_compact_set R X NX hNX Full
  (smooth_compact_carrier A) (fun _ _ => Logic.I) (smooth_compact_is_compact A).
pose Cell := @euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA.
pose S := @open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA.
pose hLocal := @metric_lipschitz_is_local R MX MY Z f hLip.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU
  f hImage hLocal S hFlat.
have hMassCell := (@compact_characteristic_current_properties R h2 m m
  (smooth_compact_carrier A) hA (e_lambda (@coordinate_basis R m) (ord_tuple m))
  AFull (fun x hx => hx)).1.
rewrite (@euclidean_top_current_vector_mass_one R h2 m) mul1e in hMassCell.
have hFiniteCell : (@CurrentMass.value R h2 m m Full hFull Cell< +oo)%E.
  rewrite hMassCell; exact: (@euclidean_smooth_compact_lebesgue_finite R m Z A).
have hFiniteS : (@CurrentMass.value R h2 m m Z hZ S< +oo)%E.
  exact: (le_lt_trans (@current_open_restriction_mass_bound R h2 m m Z Full
    hZ hFull (fun _ _ => Logic.I) Cell) hFiniteCell).
have [K hK] := hFlat.
have [L [hL hBound]] := hLip.
have hBoundK : @is_metric_lipschitz_bound R MX MY (smooth_compact_carrier K) f L.
  split; first exact: hBound.1.
  move=> x y hx hy; exact: (@hBound.2 x y
    (smooth_compact_in_domain K x hx) (smooth_compact_in_domain K y hy)).
have hImageBound := @current_flat_lipschitz_image_mass_bound R h2 m n m Z U hZ hU
  f hImage hLocal K S Q L hK hFiniteS
  ((@CurrentFlatLipschitzPushforward.laws R h2 m n m Z U hZ hU
    f hImage hLocal S hFlat).2 K hK) hBoundK.
have [a [ha hValue]] := @current_finite_mass_value R h2 m m Z hZ S hFiniteS.
rewrite hValue -EFinM in hImageBound.
exact: (le_lt_trans hImageBound (ltry (L^+m*a))).
Qed.

(** Source for [single_chart_mass_approximation_finite_mass]:
    condition (3) of 4.1.28, p. 385,
    supplies finite M(T) from its own compact
    charts. The current, open domain and degree
    are arbitrary, including m=0 and empty U. *)
Theorem single_chart_mass_approximation_finite_mass
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) :
  @is_single_chart_mass_approximable_current R h2 n m U hU T ->
  (@CurrentMass.value R h2 n m U hU T< +oo)%E.
Proof.
move=> hApprox.
have [Z [hZ [A [hA [f [hImage [hLip [hFlat hError]]]]]]]] := hApprox 1 ltr01.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU f hImage
  (@metric_lipschitz_is_local R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) Z f hLip)
  (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA) hFlat.
have hQ := @compact_unsigned_source_image_finite_mass R h2 m n Z U hZ hU
  A hA f hImage hLip hFlat.
have hDifference : (@CurrentMass.value R h2 n m U hU (T-Q)< +oo)%E.
  exact: (lt_trans hError (ltry 1)).
have hSum := @current_finite_mass_linear_combination R h2 n m U hU 1 (T-Q) Q
  hDifference hQ.
by rewrite scale1r subrK in hSum.
Qed.
