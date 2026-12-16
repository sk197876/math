(** Calderón–Zygmund (1952), Chapter I. An integrable bound
    outside the union of the enlarged stopping balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import TopologicalBorel MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From CalderonZygmund1952 Require Import StoppingRadii StoppingCells CellIntegrals
  GoodDensity WeightedCancellation CellCancellation CancellationTail
  BadMajorant StoppingCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadEstimate.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variables (mu vol : set X -> \bar R) (K : set X) (t h D : R).
Variables (I : finType) (a : I -> X) (r w : I -> R) (A : I -> set X).
Local Notation Q i := (B (a i) (r i)).
Local Notation v i := (D*(r i)^+m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation laws := (@CharacteristicFunction.laws R X).
Local Notation c := (cz_average m D r w).
Local Notation f := (cz_good_density D a r w).
Hypotheses (hp : 0 < h) (dp : 0 < D) (cells : cz_cells mu K t h a r w A).
Hypotheses (mm : is_measure mu) (mv : is_measure vol)
  (bm : forall E, borel_set E -> measure_measurable mu E)
  (meas : forall x s, measure_measurable vol (B x s))
  (volume : forall x s, 0 < s -> vol (B x s) = (D*s^+m)%:E).

(** Source for [cz_kernel_oscillation]: blueprint lem:cancel,
    eq:cancel:difference. At radius h we require the estimate
    also inside the sixteenfold ball. *)
Definition cz_kernel_oscillation (k : X -> X -> R) (C : R) :=
  forall (x z y : X) (s : R), h <= s -> B z (5*s) y ->
    (s = h \/ 16*s < mdist z x) ->
    `|k x y - k x z|*(s+mdist z x)^+m.+1 <= C*s.

(** Source for [cz_bad_estimate]: blueprint thm:weak,
    eq:weak:bad to eq:weak:A3. The bad part is the difference
    between the integral against the measure and the integral
    against the good density. *)
Theorem cz_bad_estimate (k : X -> X -> R) (U G : X -> R) (C L : R) (E : set X) :
  0 <= C -> cz_kernel_oscillation k C ->
  (forall z x, K z -> E x -> mdist z x <= L) ->
  (forall x, E x ->
    is_measure_integral mu (real_total_integrand (fun y => k x y * chi K y)) (U x)%:E) ->
  (forall x, E x -> int (fun y => k x y * f y) (G x)) ->
  exists (H : X -> R) b,
    [ /\ int H b, forall x, 0 <= H x,
         forall x, E x -> ~ (\bigcup_(i in [set i | h < r i]) B (a i) (16*r i)) x ->
           `|U x| <= `|G x| + H x &
         b <= (2*C*(D+2*(D*2^+m)))*(\sum_i w i) ].
Proof.
move=> cn osc diam ui gi.
have lo i : h <= r i by have [hi _ _] := cz_radius cells i.
have rp i := lt_le_trans hp (lo i).
have wn i := (andP (cz_weight_bound cells i)).1.
have [e [b [hi hn dom up]]] := cz_bad_majorant mv dp meas volume a L cn rp wn.
exists (fun x => 2*(\sum_i e i x*w i)), b; split=> //.
move=> x ex off.
have point i y : B (a i) (5*r i) y -> `|k x y-k x (a i)| <= e i x.
  move=> by'.
  have alt : r i = h \/ 16*r i < mdist (a i) x.
    case: (ltP h (r i))=> [lt|le].
    - right; rewrite ltNge; apply/negP=> d; apply: off; by exists i.
    by left; apply/eqP; rewrite eq_le le (lo i).
  have sumpos : 0 < r i + mdist (a i) x by apply: (lt_le_trans (rp i)); rewrite lerDl mdist_ge0.
  have pos := exprn_gt0 m.+1 sumpos.
  rewrite -(ler_pM2r pos).
  exact (le_trans (osc x (a i) y (r i) (lo i) by' alt)
    (dom i x (diam _ _ (cz_centre_in cells i) ex))).
have err := cz_cell_cancellation hp dp cells mm mv
  (fun i => bm (cz_borel cells i)) (fun i => meas _ _)
  (fun i => volume _ (rp i)) (ui x ex) (gi x ex) point.
rewrite addrC -(subrK (G x) (U x)).
exact (le_trans (ler_normD _ _) (lerD err (lexx _))).
Qed.

End BadEstimate.
