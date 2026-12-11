(** Federer 4.1.28, p. 386, proof of (4) implies (3).
    The currents obtained by restricting the original field to its
    disjoint multiplicity levels add to the current in mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentSpaces CurrentCoefficientNorms
  CurrentMassSealed CurrentDensityUP CurrentDensitySealed CurrentSummableDensityLocal
  CurrentOpenRestriction CurrentOpenTotalDensityArithmetic CurrentTotalDensityMassBound
  CurrentCarriedAmbientDensityVariation MeasureUP MeasureBasic MeasureCountableClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP MeasureIntegralUP
  CharacteristicFunctionUP CharacteristicFunctionSealed TotalScalarCutoff
  SummableRealFunctionUP RectifiableChartFinitePrefixes SummableIncreasingCutoffTails VectorLoneCharacteristicPiece
  PartialFunctionUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section DisjointSeries.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Cur := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation acts := (@current_open_total_density_action R h2 n m U hU mu).
Local Notation chi A := (@CharacteristicFunction.value R X A).
Variable g : X -> V.
Hypothesis hLp : is_measure_lp_function mu 1%R
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN))).
Variable A : nat -> set X.
Hypothesis hMeas : forall i, measure_measurable mu (A i).

(** Source for [current_disjoint_density_pieces_exist]: the currents carried by
    individual multiplicity levels in 4.1.28, p. 386, defined by their action
    on every test form as in 4.1.7, p. 356. *)
Lemma current_disjoint_density_pieces_exist (hBorel : @is_current_density_borel_measure R n mu) :
  exists Q : nat -> Cur, forall i, acts (fun x => chi (A i) x *: g x) (Q i).
Proof.
have hEach i : exists S : Cur, acts (fun x => chi (A i) x *: g x) S.
  pose w := fun x => chi (A i) x *: g x.
  have hPiece := @vector_lone_characteristic_piece R X V VN hVN mu hm (A i)
    (chi (A i)) g (@CharacteristicFunction.laws R X (A i)) (hMeas i) hLp.
  have [b hb] := @current_total_lone_mass_summable R h2 n m mu hm w hPiece.
  have hField := @current_summable_density_locally_integrable R h2 n m mu
    hm hBorel w b hPiece.2.1.1 hb.
  pose S := @CurrentDensity.value R h2 n m mu hm hBorel w hField.
  exists (@current_open_restriction R h2 n m U (fun _ => True) hU
    (fun x (_ : True) => norm_full_domain_interior NX x) (fun _ _ => Logic.I) S).
  exact: (@current_open_total_density_restriction R h2 n m U hU mu w S
    (@CurrentDensity.laws R h2 n m mu hm hBorel w hField)).
exists (fun i => projT1 (cid (hEach i))) => i; exact: projT2 (cid (hEach i)).
Qed.

(** Source for [current_disjoint_density_mass_series]: mass convergence of
    the finite multiplicity sums in 4.1.28, p. 386. Federer uses the
    integrable norm of the original field to control the omitted levels. *)
Theorem current_disjoint_density_mass_series (T : Cur) (Q : nat -> Cur) :
  (forall i j x, A i x -> A j x -> i = j) ->
  measure_almost_everywhere mu [set x | exists i, A i x] ->
  acts g T -> (forall i, acts (fun x => chi (A i) x *: g x) (Q i)) ->
  forall e : R, 0 < e -> exists N, forall s, (N <= s)%N ->
    (M (T - \sum_(i < s) Q i) < e%:E)%E.
Proof.
move=> hDisjoint hCover hT hQ.
pose P := rectifiable_chart_prefix A.
have hMeasP s : measure_measurable mu (P s) :=
  @rectifiable_chart_prefix_measurable R X mu hm A hMeas s.
have hIncreasing i j : (i <= j)%N -> P i `<=` P j :=
  @rectifiable_chart_prefix_increasing X A i j.
have hDisjointAt i j : i != j -> forall x, A i x -> A j x -> False.
  move=> hIJ x hi hj; apply: (negP hIJ); apply/eqP.
  exact: (@hDisjoint i j x hi hj).
have hFull : measure_almost_everywhere mu [set x | VN (g x) = 0 \/ exists s, P s x].
  apply: (@measure_almost_everywhere_mono R X mu hm [set x | exists i, A i x] _ _ hCover) => x [i hi].
  right; exists i.+1, i; split; first exact: ltnSn.
  exact: hi.
have [b hb] := @current_total_lone_mass_summable R h2 n m mu hm g hLp.
have [a [hTail hLimit]] := @summable_increasing_cutoff_tails R X mu hm
  (fun x => VN (g x)) b P (fun x => real_seminorm_nonnegative hVN.1 _) hb
  hMeasP hIncreasing hFull.
have hBound s : (M (T - \sum_(i < s) Q i) <= (a s)%:E)%E.
  pose v := fun x => g x - \sum_(i < s) chi (A i) x *: g x.
  have hAct := @current_open_total_density_difference R h2 n m U hU mu hm
    g (fun x => \sum_(i < s) chi (A i) x *: g x) T (\sum_(i < s) Q i) hT
    (@current_open_total_density_finite_sum R h2 n m U hU mu hm [the finType of 'I_s]
      (fun i x => chi (A i) x *: g x) (fun i => Q i) (fun i => hQ i)).
  have hNorm : (fun x => VN (v x)) = total_scalar_cutoff (~` P s) (fun x => VN (g x)).
    apply: funext=> x.
    exact: (@rectifiable_chart_prefix_residual_norm R X V VN hVN.1 A g hDisjointAt s x).
  apply: (@current_total_density_mass_bound R h2 n m U hU mu hm v _ (a s)%:E _ hAct).
  by rewrite hNorm; exact: hTail s.
move=> e he; have [N hN] := hLimit e he; exists N => s hs.
apply: le_lt_trans (hBound s) _; rewrite lte_fin; exact: hN s hs.
Qed.
End DisjointSeries.
