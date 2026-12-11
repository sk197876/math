(** Federer (1969), 4.1.28, p. 386:
    the original mass limit of finite
    density-current prefixes is represented by
    the same full L1 and whole
    pointwise field sum. No common compact
    bound on the summands is imposed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentVectorCompleteness CurrentSpaces
  CurrentMassSealed CurrentMassWeakConvergence CurrentWeakSequenceLimit CurrentDensityUP
  CurrentOpenTotalDensityArithmetic CurrentSummableDensityComparison
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureAlmostUP
  MeasureLpConvergence NonnegativeSum SummableFieldSealed SummableFieldLaws
  SummableFieldPrefixMetric SummableFieldRawSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SummableDensitySeries.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Hypothesis hBorel : @is_current_density_borel_measure R n gamma.
Local Notation W := (@SummableField.space R XT V VN hVN gamma hGamma).
Local Notation value := (@summable_field_value R XT V VN hVN gamma hGamma).
Local Notation size := (@summable_field_size R XT V VN hVN gamma hGamma).
Variable u : nat -> W.
Variable a : nat -> R.
Variable Q : nat -> C.
Variable T : C.
Hypothesis hA : forall i, 0<=a i.
Hypothesis hFinite : (nonnegative_sum setT (fun i => (a i)%:E)< +oo)%E.
Hypothesis hBound : forall i, size (u i)<=a i.
Hypothesis hAction : forall i,
  @current_open_total_density_action R h2 n m U hU gamma (value (u i)) (Q i).
Hypothesis hMassLimit : forall epsilon : R, 0<epsilon ->
  exists k, forall j, (k<=j)%N -> (M ((T-\sum_(i<j) Q i)%R)<epsilon%:E)%E.
Local Notation S := (fun k => \sum_(i<k) u i).
Local Notation P := (fun k => \sum_(i<k) Q i).

(** Source for [full_summable_density_series_limit]:
    the actual current limit and the
    original full L1 series have the
    same all-test action, 4.1.28, p. 386.
    The only density constructor used is
    the earlier independently specified opaque current
    of 4.1.7, p. 356. *)
Theorem full_summable_density_series_limit :
  exists w : W,
    @current_open_total_density_action R h2 n m U hU gamma (value w) T /\
    converges_in_lp_norm gamma VN 1
      (fun k => partial_function_total (value (S k)))
      (partial_function_total (value w)) /\
    measure_almost_everywhere gamma [set x |
      (fun k => value (S k) x) @ \oo --> value w x /\
      (nonnegative_sum setT (fun i => (VN (value (u i) x))%:E)< +oo)%E].
Proof.
have [w [hLimit hPointwise]] := @full_summable_field_raw_series R XT V VN hVN
  (@current_multivector_mass_complete R h2 n m) gamma hGamma u a hA hFinite hBound.
have [SCurrent hSAction] := @full_summable_density_current_exists R h2 n m U hU
  gamma hGamma hBorel w.
have hPrefixAction k : @current_open_total_density_action R h2 n m U hU gamma
    (value (S k)) (P k).
  have h := @current_open_total_density_finite_sum R h2 n m U hU gamma hGamma
    'I_k (fun i => value (u i)) (fun i => Q i) (fun i => hAction i).
  have hValue : value (S k)=(fun x => \sum_(i<k) value (u i) x).
    apply: funext=> x; exact: full_summable_field_value_prefix.
  by rewrite hValue.
have hSWeak : @is_current_weak_sequence_limit R h2 n m U hU P SCurrent.
  apply: current_mass_convergence_is_weak=> epsilon hEpsilon.
  have [k hK] := hLimit epsilon hEpsilon.
  exists k=> j hJ.
  have hMass := @full_summable_density_difference_mass R h2 n m U hU gamma hGamma
    w (S j) SCurrent (P j) hSAction (hPrefixAction j).
  have hSize : size (w-S j)=size (S j-w) :=
    real_seminorm_subtract (@summable_field_size_seminorm R XT V VN hVN gamma hGamma) _ _.
  rewrite hSize -(@full_summable_field_distance R XT V VN hVN gamma hGamma (S j) w)
    in hMass.
  exact: le_lt_trans hMass (hK j hJ).
have hTWeak := @current_mass_convergence_is_weak R h2 n m U hU P T hMassLimit.
have hEqual : SCurrent=T :=
  @current_weak_sequence_limit_unique R h2 n m U hU P SCurrent T hSWeak hTWeak.
exists w; split; first by rewrite -hEqual.
by split.
Qed.
End SummableDensitySeries.
