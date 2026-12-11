(** Federer (1969), 4.1.28, p. 386:
    on the finite rectifiable union the
    actual tangents of all nonzero summands
    agree. Their absolutely summable integer vectors
    therefore have an integer limit on
    that same line. The zero cancellation
    locus is removed only after the sum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import HilbertFormCompactness
  ModuleQuotient RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorNorm
  AssociatedSubspace FiniteExteriorPowers CurrentCoefficientNorms
  CurrentIntegerTangentLineLimit HausdorffMeasure FiniteMeasurableTangentRestriction
  MeasureApproximateTangentUP MeasureRestriction MeasureUP MeasureAlmostUP
  MeasureAlmostBasic NonnegativeSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerDensitySeriesGeometry.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Hypothesis hM : (0<m)%N.
Local Notation X := (R_n R n).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable B : nat -> set X.
Variable f : nat -> X -> V.
Variable W : set X.
Variable g : X -> V.
Hypothesis hB : forall i, measure_measurable H (B i).
Hypothesis hW : measure_measurable H W.
Hypothesis hBW : forall i, B i `<=` W.
Hypothesis hFiniteW : (H W< +oo)%E.
Hypothesis hOff : forall i x, ~B i x -> f i x=0.
Hypothesis hGeometry : forall i, measure_almost_everywhere_on H (B i) [set x |
  exists q : nat, simple (f i x) /\ (0<q)%N /\ EN (f i x)=q%:R /\
    measure_approximate_tangent_cone hNX (measure_restrict H (B i)) m x=
      [set z | FedererSimple.T (f i x) z]].
Hypothesis hPointwise : measure_almost_everywhere H [set x |
  (fun k => (\sum_(i<k) f i x : real_norm_metric_space hVN)) @ \oo --> (g x : real_norm_metric_space hVN) /\
  (nonnegative_sum setT (fun i => (VN (f i x))%:E)< +oo)%E].

(** Source for [integer_density_series_carrier_geometry]:
    the sum has exactly the original
    tangent and positive integer length at
    its nonzero points, 4.1.28, p. 386.
    The union carrier is finite in
    measure; no common compact carrier is
    required. Positive degree retains simplicity at
    zero while cancellation is handled separately. *)
Theorem integer_density_series_carrier_geometry :
  measure_almost_everywhere H [set x | ~W x -> g x=0] /\
  measure_almost_everywhere_on H W [set x |
    simple (g x) /\ (g x!=0 -> exists q : nat, (0<q)%N /\ EN (g x)=q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H W) m x=
        [set z | FedererSimple.T (g x) z])].
Proof.
have hOne i : measure_almost_everywhere H [set x | B i x ->
    simple (f i x) /\ (exists q : nat, EN (f i x)=q%:R) /\
      measure_approximate_tangent_cone hNX (measure_restrict H W) m x=
        [set z | FedererSimple.T (f i x) z]].
  have hTangent := @finite_measurable_subset_approximate_tangent_equal R m n W (B i)
    hW (hB i) (@hBW i) hFiniteW.
  have hG := (measure_almost_everywhere_on_implication H (B i) _).1 (hGeometry i).
  have hT := (measure_almost_everywhere_on_implication H (B i) _).1 hTangent.
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH hG hT))=> x [hGX hTX] hBX.
  have [q [hSimple [_ [hNorm hCone]]]] := hGX hBX.
  split; first exact: hSimple.
  split; first by exists q.
  exact: eq_trans (esym (hTX hBX)) hCone.
have hAll := @measure_almost_everywhere_countable R X nat H hH setT
  (fun i => [set x | B i x -> simple (f i x) /\
    (exists q : nat, EN (f i x)=q%:R) /\
    measure_approximate_tangent_cone hNX (measure_restrict H W) m x=
      [set z | FedererSimple.T (f i x) z]])
  (countableP _) (fun i _ => hOne i).
split.
- apply: (measure_almost_everywhere_mono hH _ hPointwise)=> x [hCvg _] hNotW.
  have hZero i : f i x=0.
    apply: (@hOff i x)=> hBX; exact: hNotW (@hBW i x hBX).
  pose M := real_norm_metric_space hVN.
  pose S := fun k => (\sum_(i<k) f i x : M).
  have hPrefix k : S k=0 by apply: big1=> i _; exact: hZero.
  have hEventual : \forall k \near \oo, [set (0 : M)] (S k).
    exists 0%N=> // k _; exact: hPrefix.
  have hClosed : @closed M [set (0 : M)] :=
    compact_closed (@metric_hausdorff R M) (@compact_set1 M (0 : M)).
  have hProper : ProperFilter (\oo : set_system nat) by typeclasses eauto.
  exact: (@closed_cvg nat M \oo hProper S [set (0 : M)]
    hClosed hEventual (g x) hCvg).
- apply: (measure_almost_everywhere_on_implication H W _).2.
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH hAll hPointwise))=> x [hAt [hCvg hFinite]] _.
  have hTerms i : f i x!=0 -> simple (f i x) /\
      (exists q : nat, EN (f i x)=q%:R) /\
      [set z | FedererSimple.T (f i x) z]=
        measure_approximate_tangent_cone hNX (measure_restrict H W) m x.
    move=> hNonzero.
    have hBX : B i x.
      apply: contrapT=> hNot; by move: hNonzero; rewrite (@hOff i x hNot) eqxx.
    have [hSimple [hInteger hCone]] := hAt i Logic.I hBX.
    split; first exact: hSimple; split; first exact: hInteger; exact: esym hCone.
  have [hSimple hInteger] := @current_integer_tangent_line_limit R h2 n m
    (fun i => f i x) (measure_approximate_tangent_cone hNX (measure_restrict H W) m x)
    (g x) hM hTerms hFinite hCvg.
  split; first exact: hSimple.
  move=> hNonzero; have [q [hQ [hNorm hCone]]] := hInteger hNonzero.
  exists q; split; first exact: hQ; split; first exact: hNorm; exact: esym hCone.
Qed.
End IntegerDensitySeriesGeometry.
