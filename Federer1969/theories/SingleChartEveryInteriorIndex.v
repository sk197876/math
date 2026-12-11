(** Federer (1969), 4.1.28, pp. 384–385:
    condition (3) implies the literal condition (2).
    Every original compact K whose interior contains
    spt T is retained. Trim each original mass
    approximant above spt T, use the integer-box
    approximation in f-inverse(IntK), and apply the
    earlier fixed-K mass closure. No finite-mass,
    normality or representation hypothesis is added. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentMassSealed SmoothCompactSet LipschitzUP LipschitzBasic
  OpenEuclideanCharacteristicCurrent FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  RectifiableCurrentApproximationUP RectifiableCurrentMassClosed
  RectifiableCurrentCharacterisationUP SingleChartSupportTrimming
  CompactCharacteristicChartRectifiable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [single_chart_every_interior_index_rectifiable]:
    the original implication (3) to (2) of
    4.1.28, p. 385, on an arbitrary open
    U. The compact index remains universally quantified;
    no index at spt T is asserted. The
    proof applies equally in degree zero. *)
Theorem single_chart_every_interior_index_rectifiable
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (T : @current_space R h2 n U hU m) :
  @is_single_chart_mass_approximable_current R h2 n m U hU T ->
  @is_every_interior_index_rectifiable_current R h2 n m U hU T.
Proof.
move=> hApprox K hInterior.
apply: (@rectifiable_current_mass_closed R h2 n m U hU K T)=> epsilon hEpsilon.
have [Z [hZ [A [hA [f [hImage [hLip [hFlat hError]]]]]]]] := hApprox epsilon hEpsilon.
pose hLocal := metric_lipschitz_is_local hLip.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU
  f hImage hLocal
  (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA) hFlat.
have hFinite : (@CurrentMass.value R h2 n m U hU (T-Q)< +oo)%E.
  exact: lt_trans hError (ltry epsilon).
have [W [hW [C [hC [hImageW [hLipW [hFlatC [hWZ [hInside [_ hTrimError]]]]]]]]]] :=
  @single_chart_support_trimming R h2 m n Z U hZ hU A hA f hImage hLip hFlat
    K T hInterior hFinite.
pose S := @CurrentFlatLipschitzPushforward.value R h2 m n m W U hW hU
  f hImageW (metric_lipschitz_is_local hLipW)
  (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC) hFlatC.
have hSourceK : forall x, W x -> smooth_compact_carrier K (f x).
  move=> x hx; exact: interior_subset (@hInside x hx).
have hRectifiable := @compact_characteristic_chart_rectifiable R h2 m n W U hW hU
  C hC f hImageW hLipW hFlatC K hSourceK.
exists S; split; first exact: hRectifiable.
exact: le_lt_trans hTrimError hError.
Qed.
