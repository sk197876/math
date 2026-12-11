(** Federer (1969), 4.2.26, p. 431. Choose a cubical translation
    with the original 4.2.9 bounds for the two variation measures
    and finite weighted variation series for the approximation
    errors. The choice avoids a prescribed Lebesgue-null set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP NonnegativeSum
  EuclideanLebesgueDimensions CubicalRetractionSymmetry
  CubicalRetractionIntegral DeformationTheoremTranslation
  NuDeformationTranslationIntegral NuDeformationTranslationSeries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationTranslation.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation D := (@setT nat).
Local Notation W := (@nu_deformation_weighted_integral R n).

(** Source for [nu_deformation_error_series]: the summable families
    of variation errors to be translated in the deformation modulo
    nu, Federer 4.2.26, p. 431. Each series has a degree, and its
    unweighted total variations have finite sum. *)
Definition nu_deformation_error_series (d : nat -> nat)
    (errors : nat -> nat -> set E -> \bar R) : Prop :=
  forall j, (d j <= n)%N /\
    (forall i, is_measure (errors j i) /\ is_radon_measure (errors j i)) /\
    (nonnegative_sum D (fun i => errors j i setT) < +oo)%E.

Local Notation series_finite d errors a :=
  (forall j, (nonnegative_sum D (fun i => W (errors j i) (d j) a) < +oo)%E).

(** Source for [nu_deformation_good_translation]: the translation
    choice of 4.2.7(2), p. 404, as used in 4.2.9, p. 406, retains
    the printed constant under countably many simultaneous
    weighted summability requirements. This supplies the
    translation in the proof modulo nu, 4.2.26, p. 431. *)
Theorem nu_deformation_good_translation k (rho : 'I_k -> set E -> \bar R)
    (degrees : 'I_k -> nat) (d : nat -> nat)
    (errors : nat -> nat -> set E -> \bar R) (N : set E) :
  (forall i, (degrees i <= n)%N) ->
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i) /\
    (rho i setT < +oo)%E) ->
  nu_deformation_error_series d errors -> Leb N = 0%E ->
  exists a, ~ N a /\ A a /\
    (forall i,
      (W (rho i) (degrees i) a <=
        (k * 'C(n, degrees i))%:R%:E * rho i setT)%E /\
      (W (rho i) (degrees i) a < +oo)%E) /\
    series_finite d errors a.
Proof.
move=> hd hRadon hErrors hNull.
pose bad j := A `\`
  [set a | (nonnegative_sum D (fun i => W (errors j i) (d j) a) < +oo)%E].
have hBad j : Leb (bad j) = 0%E.
  have [hj [hRadonErrors hSum]] := hErrors j.
  exact: (@nu_deformation_weighted_series_almost R n (d j) (errors j)
    hj (fun i => (hRadonErrors i).1) (fun i => (hRadonErrors i).2) hSum).
pose exceptions := \bigcup_(j in D) bad j.
have hExceptions : Leb exceptions = 0%E.
  exact: (@measure_null_countable_union R E nat Leb
    (euclidean_lebesgue_is_measure R n) D bad (countableP D)
    (fun j _ => hBad j)).
have hCombined := measure_null_union (euclidean_lebesgue_is_measure R n)
  hNull hExceptions.
have hGood := federer_4_2_7_2 (fun i => (hRadon i).1)
  (fun i => (hRadon i).2.1) hd.
have [a [[ha hBounds] hAvoid]] := deformation_good_point hGood hCombined.
exists a; split; first by move=> hNa; apply: hAvoid; left.
split; first exact: ha.
split.
  move=> i; have [v hv hBound] := hBounds i.
  have hW := (@nu_deformation_weighted_integral_laws R n (rho i)
    (degrees i) a (hRadon i).1 (hRadon i).2.1).1.
  rewrite (measure_integral_unique hW hv); split; first exact: hBound.
  have hFin := (hRadon i).2.2.
  apply: le_lt_trans hBound _.
  apply: lte_mul_pinfty => //.
  by rewrite lee_fin ler0n.
move=> j; apply: contrapT => hFail; apply: hAvoid; right.
exists j; first exact: I.
exact: conj ha hFail.
Qed.

(** Source for [nu_deformation_good_translation_positive]: the
    two main measures in positive degree have the constants of
    Federer 4.2.9, p. 406, with the additional series for its
    modulo-nu extension, 4.2.26, p. 431. *)
Corollary nu_deformation_good_translation_positive j
    (rho sigma : set E -> \bar R) (d : nat -> nat)
    (errors : nat -> nat -> set E -> \bar R) (N : set E) :
  (j < n)%N ->
  is_measure rho -> is_radon_measure rho -> (rho setT < +oo)%E ->
  is_measure sigma -> is_radon_measure sigma -> (sigma setT < +oo)%E ->
  nu_deformation_error_series d errors -> Leb N = 0%E ->
  exists a, ~ N a /\ A a /\
    ((W rho j.+1 a <= (2 * 'C(n, j.+1))%:R%:E * rho setT)%E /\
     (W rho j.+1 a < +oo)%E) /\
    ((W sigma j a <= (2 * 'C(n, j))%:R%:E * sigma setT)%E /\
     (W sigma j a < +oo)%E) /\
    series_finite d errors a.
Proof.
move=> hj hR hRR hFR hS hRS hFS hErrors hNull.
pose measures (i : 'I_2) := if val i == 0%N then rho else sigma.
pose degrees (i : 'I_2) := if val i == 0%N then j.+1 else j.
have hDegree i : (degrees i <= n)%N.
  by rewrite /degrees; case: ifP=> _; [exact: hj|exact: ltnW].
have hRadon i : is_measure (measures i) /\ is_radon_measure (measures i) /\
    (measures i setT < +oo)%E.
  by rewrite /measures; case: ifP=> _; split=> //; split.
have [a [hN [hA [hMain hSeries]]]] :=
  nu_deformation_good_translation hDegree hRadon hErrors hNull.
exists a; split=> //; split=> //; split; first exact: hMain ord0.
split; first exact: hMain (lift ord0 ord0).
exact: hSeries.
Qed.

(** Source for [nu_deformation_good_translation_zero]: in degree
    zero the single main measure has factor one, as in the
    4.2.7 application on p. 408 for 4.2.9, with the additional
    series in the modulo-nu version, 4.2.26, p. 431. *)
Corollary nu_deformation_good_translation_zero (rho : set E -> \bar R)
    (d : nat -> nat) (errors : nat -> nat -> set E -> \bar R) (N : set E) :
  is_measure rho -> is_radon_measure rho -> (rho setT < +oo)%E ->
  nu_deformation_error_series d errors -> Leb N = 0%E ->
  exists a, ~ N a /\ A a /\
    ((W rho 0%N a <= rho setT)%E /\ (W rho 0%N a < +oo)%E) /\
    series_finite d errors a.
Proof.
move=> hR hRR hFR hErrors hNull.
pose measures (i : 'I_1) := rho.
pose degrees (i : 'I_1) := 0%N.
have hDegree i : (degrees i <= n)%N := leq0n n.
have hRadon i : is_measure (measures i) /\ is_radon_measure (measures i) /\
    (measures i setT < +oo)%E := conj hR (conj hRR hFR).
have [a [hN [hA [hMain hSeries]]]] :=
  nu_deformation_good_translation hDegree hRadon hErrors hNull.
exists a; split=> //; split=> //; split; last exact: hSeries.
by have := hMain ord0; rewrite /measures /degrees bin0 muln1 mul1e.
Qed.
End NuDeformationTranslation.
