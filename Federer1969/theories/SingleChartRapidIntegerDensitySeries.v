(** Federer (1969), 4.1.28, pp. 385–386:
    select each unsigned chart on the
    preceding residual and apply 4.1.25.
    The original rectifiable subgroup keeps every
    residual in the class, using the
    already preceding implications (3) to (2)
    to (1). The published erratum's restriction
    of the mass estimate to j>1
    is retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry SmoothCompactSet CurrentMassBasic CurrentMassSealed
  CurrentFiniteMassLinearBound CurrentMassConvergenceUP IntegralCurrentClassesUP
  RectifiableCurrentBasic IntegralCurrentUnionGroups TopologicalGroupUP
  RectifiableCurrentCharacterisationUP RectifiableEveryInteriorIndex
  SingleChartEveryInteriorIndex RectifiableSingleUnsignedChart
  UnsignedCurrentChartUP UnsignedChartAmbientOmega UnsignedChartIntegerTangentDensity
  CurrentFlatLipschitzPushforwardSealed OpenEuclideanCharacteristicCurrent
  LipschitzBasic RapidResidualSeries NonnegativeSum GeometricUniformTail.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RapidIntegerDensitySeries.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation Good := (@is_unsigned_current_chart R h2 n m U hU).
Local Notation M := (@CurrentMass.value R h2 n m U hU).

(** Source for [single_chart_rapid_integer_density_series]:
    the original inductively chosen η_j and
    f_j on pp. 385–386. Each term
    is the actual unsigned chart image
    with the original integer tangent-density representation.
    Their mass-summable series converges to T
    in the original mass, without a
    common compact carrier hypothesis.
    See Federer 4.1.28, pp. 385–386. *)
Theorem single_chart_rapid_integer_density_series (T : C) :
  (0<m)%N -> @compact (real_norm_metric_space hNX)
    (@current_support R h2 n U hU m T) ->
  @is_single_chart_mass_approximable_current R h2 n m U hU T ->
  exists u : nat -> C, exists a : nat -> R,
    (forall k, Good (u k)) /\
    (forall k, @is_integer_tangent_density_current R h2 n m U hU (u k)) /\
    (forall k, 0 <= a k) /\
    (nonnegative_sum setT (fun k => (a k)%:E) < +oo)%E /\
    (forall k, (M (u k) <= (a k)%:E)%E) /\
    @is_current_mass_sequence_limit R h2 n m U hU
      (fun k => \sum_(i<k) u i) T /\
    (forall k, (M ((T-\sum_(i<k.+1) u i)%R) <
      (((2 : R)^-1)^+(k+3)%N)%:E)%E) /\
    (forall k, (M (u k.+1) < (((2 : R)^-1)^+(k+2)%N)%:E)%E).
Proof.
move=> hM hCompact hApprox.
have hRectT : Rect T.
  exact: (@rectifiable_every_interior_index R h2 n m U hU T hCompact
    (@single_chart_every_interior_index_rectifiable R h2 n m U hU T hApprox)).
have hFinite (S : C) : Rect S -> (M S < +oo)%E.
  move=> [K hS]; exact: (@rectifiable_current_finite_mass R h2 n m U hU K S hS).
have hGoodRect (S : C) : Good S -> Rect S.
  move=> hS.
  exact: (@rectifiable_every_interior_index R h2 n m U hU S
    (@unsigned_current_chart_compact_support R h2 n m U hU S hS)
    (@single_chart_every_interior_index_rectifiable R h2 n m U hU S
      (@unsigned_current_chart_mass_approximable R h2 n m U hU S hS))).
have hSubtract (S Q : C) (hS : Rect S) (hQ : Rect Q) :
    (M ((S-Q)%R) <= M S+M Q)%E.
  have [a [ha hA]] := @current_finite_mass_value R h2 n m U hU S (@hFinite S hS).
  have [b [hb hB]] := @current_finite_mass_value R h2 n m U hU Q (@hFinite Q hQ).
  have hABound : (M S <= a%:E)%E by rewrite hA.
  have hBBound : (M Q <= b%:E)%E by rewrite hB.
  have h := @current_finite_mass_linear_bound R h2 n m U hU (-1) Q S b a
    hBBound hABound.
  rewrite scaleN1r addrC normrN normr1 mul1r in h.
  rewrite hA hB -EFinD (addrC a b); exact: h.
have hSelect (S : C) (hS : Rect S) epsilon (hEpsilon : 0 < epsilon) :
    exists Q : C, Good Q /\ (M ((S-Q)%R) < epsilon%:E)%E.
  have hChartApprox := @rectifiable_current_single_unsigned_chart R h2 n m U hU hM S hS.
  have [Z [hZ [A [hA [f [hImage [hLip [hFlat hError]]]]]]]] :=
    hChartApprox epsilon hEpsilon.
  pose Q := @CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU
    f hImage (metric_lipschitz_is_local hLip)
    (@open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA) hFlat.
  exists Q; split; last exact: hError.
  exists Z,hZ,A,hA,f,hImage,hLip,hFlat; reflexivity.
have [u [a [hCharts [hRect [hA [hSum [hBound [hError hLater]]]]]]]] :=
  @rapid_residual_series_exists R C Rect Good M T
    (@rectifiable_current_union_subgroup R h2 n m U hU)
    (@current_mass_nonnegative R h2 n m U hU) hSubtract hFinite hGoodRect hSelect hRectT.
have hLimit : @is_current_mass_sequence_limit R h2 n m U hU
    (fun k => \sum_(i<k) u i) T.
  move=> epsilon hEpsilon.
  pose q : R := 1/2.
  have hQ : 0 < q < 1 by rewrite /q; apply/andP; split; lra.
  have [N hN] := @geometric_uniform_tail R q 1 epsilon hQ (ler01) hEpsilon.
  exists N.+1 => i; case: i => [|i] hI; first by rewrite leqn0 in hI.
  apply: (lt_trans (hError i)); rewrite lte_fin.
  have hNI : (N<=i)%N := hI.
  have hN3 : (N<=i+3)%N := leq_trans hNI (leq_addr 3 i).
  have h := hN (i+3)%N hN3; by rewrite mulr1 /q div1r in h.
exists u,a; split; first exact: hCharts.
split; first by move=> k; exact: (@unsigned_chart_integer_tangent_density R h2 n m U hU (u k) hM (hCharts k)).
split; first exact: hA.
split; first exact: hSum.
split; first exact: hBound.
split; first exact: hLimit.
by split.
Qed.
End RapidIntegerDensitySeries.
