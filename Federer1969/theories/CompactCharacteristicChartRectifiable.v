(** Federer (1969), 4.1.28, p. 385:
    after support trimming, approximate the compact
    parameter set by the original integral rectangular
    chains in f-inverse(IntK). The sharp mass estimate
    transfers the symmetric-difference error to the
    actual Lipschitz image. This proves original same-K
    rectifiability without assuming it for arbitrary
    measurable real contractions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed LipschitzUP LipschitzBasic FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzMassDifference
  EuclideanLebesgueDimensions MeasureUP OpenEuclideanCharacteristicCurrent
  PolyhedralCurrentAlgebra PolyhedralCurrentFlat RectifiableCurrentApproximationUP
  CompactCharacteristicIntegerApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_characteristic_chart_rectifiable]:
    the original rectangular step of (3) implies
    (2) in 4.1.28, p. 385. Its
    support restriction is expressed by the source
    neighbourhood mapping into K, as internally obtained
    by support trimming. All original endpoint cases
    and the sharp Lipschitz power remain included. *)
Theorem compact_characteristic_chart_rectifiable
    (R : realType) (h2 : (1+1:R)!=0) m n
    (W : set (R_n R m)) (U : set (R_n R n))
    (hW : forall x, W x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) W x)
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (C : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) W)
    (hC : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier C))
    (f : R_n R m -> R_n R n) (hImage : forall x, W x -> U (f x))
    (hLip : @is_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) W f)
    (hFlat : @is_flat_current R h2 m m W hW
      (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC))
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (hSourceK : forall x, W x -> smooth_compact_carrier K (f x)) :
  @is_rectifiable_current_supported_in R h2 n m U hU K
    (@CurrentFlatLipschitzPushforward.value R h2 m n m W U hW hU f hImage
      (metric_lipschitz_is_local hLip)
      (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC) hFlat).
Proof.
move=> epsilon hEpsilon.
pose S := @open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC.
pose hLocal := metric_lipschitz_is_local hLip.
pose Image := @CurrentFlatLipschitzPushforward.value R h2 m n m W U hW hU f hImage hLocal.
have [L [hL hBound]] := hLip.
pose c := L^+m.
have hCNonnegative : 0<=c by rewrite /c; exact: exprn_ge0 hBound.1.
have hDenominator : 0<1+c := ltr_pwDl ltr01 hCNonnegative.
pose delta := epsilon/(1+c).
have hDelta : 0<delta := divr_gt0 hEpsilon hDenominator.
have hSplit : (1+c)*delta=epsilon.
  by rewrite /delta mulrC divfK // gt_eqF.
have hCStrict : c<1+c.
  by rewrite ltrDr ltr01.
have hSmall : c*delta<epsilon.
  by rewrite -hSplit (ltr_pM2r hDelta).
have [J [P [_ [hP hError]]]] := @compact_characteristic_integer_approximation
  R h2 m W hW C hC delta hDelta.
pose hPFlat : @is_flat_current R h2 m m W hW P := ex_intro _ J (@integral_polyhedral_current_flat_supported
  R h2 m m W hW J P hP).
pose Q := @polyhedral_lipschitz_image R h2 m n m W U hW hU J f hImage hLip P hP.
have hFinite : (@CurrentMass.value R h2 m m W hW (S-P)< +oo)%E.
  exact: lt_trans hError (ltry delta).
have hMass := @current_flat_lipschitz_mass_difference_bound R h2 m n m W U hW hU
  f hImage hLocal S P hFlat hPFlat L hBound hFinite.
have hCoefficient : (0<=c%:E)%E by rewrite lee_fin.
have hScaled := lee_wpmul2l hCoefficient (ltW hError).
have hQ : Q=Image P hPFlat by reflexivity.
change (is_true ((@CurrentMass.value R h2 n m U hU (Image S hFlat-Image P hPFlat)<=
  c%:E*@CurrentMass.value R h2 m m W hW (S-P))%E)) in hMass.
have hUpper := le_trans hMass hScaled.
rewrite -EFinM in hUpper.
have hImageError : (@CurrentMass.value R h2 n m U hU (Image S hFlat-Q)<epsilon%:E)%E.
  rewrite hQ; apply: le_lt_trans hUpper _.
  by rewrite lte_fin.
exists Q; split; last exact: hImageError.
exists m,W,hW,J,f,hImage,hLip,P,hP; split; last reflexivity.
move=> x hx; exact: (@hSourceK x (smooth_compact_in_domain J x hx)).
Qed.
