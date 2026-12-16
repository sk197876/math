(** OpenAI (2026), Lemma 8.1. The projected masses of the enlarged cells. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import RadialKernel RadialWeights MeanCutoff
  InwardCollarDepth InwardCutoffProfile InwardWeightEstimate InwardSignedWeight
  InwardProduct InwardMesh InwardCover InwardTent.

From Federer Require Import HilbertFormCompactness NormCoordinateSystemUP
  RealMetricBackground CoveringFamilyUP.
From OpenAI2026aer Require Import BaseDistance InwardChartRadius InwardContinuous
  ChartPullback InwardCellWeights.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP MeasureDensity MeasurePushforward MeasureSupport
  TopologicalBorel BorelFunctionUP BorelFunctionBasic CompactSupportFunctionUP.
From OpenAI2026aer Require Import SelectionMeasure InwardImageSum InwardChartFamily.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardFamilyEnergy.
Variables (R : realType) (m n : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation depth := (@aer_inward_depth R).
Variables (r h L : R).
Variables (p : nat) (M : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h L).
Local Notation K := ((4*(L+1))^+m).
Local Notation A := (4+8*K).
Local Notation G := ((p%:R:R)+2*M).
Local Notation D x := (depth r (N x^+2)).
Local Notation w x := (aer_phi p r (N x^+2)).
Variables (k : nat) (z : 'I_k -> X) (f df : R -> R).
Local Notation theta := (@aer_inward_piece R X l k z).
Local Notation bulk := (fun x : X => aer_inward_bulk p r h f (N x^+2)).
Local Notation hit := (fun i x => aer_inward_hit (L* l) (z i) x).
Local Notation J i := (2^+p*w (z i)).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1) (large : 1 <= L)
  (profile : aer_inward_profile f df M)
  (cover : aer_inward_cover r t l L z).
Local Notation cut := (aer_inward_profile_cut profile).
Local Notation centres := (aer_inward_cover_range cover).
Local Notation mesh := (@aer_inward_mesh_size R r h L rp hp small large).
Local Notation cmp := (@aer_inward_cell_weight R m r h L rp hp small large p).
Local Notation room := (@aer_inward_enlargement R m r h L rp hp small large).
Local Notation inn i x := (mdist (z i) x < l).
Local Notation hA := (@euclidean_inner_productP R n).
Local Notation Y := (inner_metric_space hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GV := (inner_norm_real_norm hA).
Variables (S W : set Y) (A0 Q0 : set X) (phi : Y -> X) (psi : X -> Y).
Hypothesis chart : is_norm_coordinate_system GV GN S W A0 phi psi 2%N.
Variables (U : set Y) (s rho : Y -> R) (u : Y -> Y).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A0 psi rho)
  (far : forall y, S y -> ~ W y -> r^+2 <= s y)
  (in0 : forall x, N x < r -> Q0 x)
  (qa : Q0 `<=` A0)
  (pp : (0 < p)%N) (wide : 20 <= L).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).
Local Notation cell i := (ob (z i) (4*(5* l))).
Local Notation big0 i := (cb (z i) (4*(5* l))).
Local Notation patch := (psi @` Q0).
Local Notation back := (aer_chart_lift phi psi Q0).
Local Notation chi := (@CharacteristicFunction.value R Y).
Local Notation law := (@CharacteristicFunction.laws R Y).
Local Notation C := (@aer_inward_weight_constant R m L p M).
Local Notation v := (@aer_inward_cell_test R m r h L p M k z f).
Local Notation signed := (@aer_inward_cell_signed R m r h L p M k z f df
  rp hp small large profile cover).
Local Notation part := (@aer_inward_weight_unity R m r h L p M k z f df
  rp hp small large profile cover).
Local Notation poly y := (aer_phi p r (s y)).
Local Notation bulk0 y := (aer_inward_bulk p r h f (s y)).
Local Notation q0 i := (w (z i)).
Variables (T : topologicalType) (mu : set T -> \bar R) (F : T -> Y).
Local Notation line := (real_line_metric R).
Variables (weight : T -> line) (P : set T).
Local Notation D0 := (measure_pushforward F (measure_with_density mu (real_total_integrand weight))).
Hypotheses (cq : compact Q0) (mm : is_measure mu) (rad : is_radon_measure mu)
  (cf : continuous F) (into : forall x, S (F x))
  (wn : forall x, 0 <= weight x) (cw : continuous weight)
  (cp : compact P) (inside : forall x, measure_support mu x -> patch (F x) -> P x).
Local Notation int mu0 g a := (is_measure_integral mu0 (real_total_integrand g) a%:E).
Variables (scale E0 : R).
Hypotheses (sn : 0 <= scale)
  (total : int mu (fun x => scale*poly (F x)*weight x) E0).
Local Notation space0 := (@aer_inward_family_room R m n r h L k z
  rp hp small large cover S W A0 Q0 phi psi chart U s rho u dist normal in0 qa wide).
Local Notation part1 := (@aer_inward_family_signed_sum R m n r h L p M k z f df
  rp hp small large profile cover S W A0 Q0 phi psi chart U s rho u dist normal far in0 qa pp).
Local Notation part2 := (@aer_inward_family_cover_sum R m n r h L p k z
  rp hp small large cover S W A0 Q0 phi psi chart U s rho u dist normal far in0 qa wide).


(** Source for [aer_inward_family_energy]: blueprint eq:in:bulkvariation.
    Compare the sum of the energies on the enlarged balls
    with one weighted integral on the original tube. *)
Theorem aer_inward_family_energy :
  exists d : 'I_k -> R,
    (forall i, 0 <= d i /\ D0 (psi @` cell i) = (d i)%:E) /\
    (\sum_i scale*q0 i*d i) <= K*2^+p*E0.
Proof.
have sub i : cell i `<=` Q0.
  by move=> x close; apply: (space0.2 i).1; exact (ltW close).
have borel i : @borel_set Y (psi @` cell i).
  exact ((aer_selection_image chart cq qa).2 _ (sub i)
    (open_borel_set (@metric_open_ball_open R X (z i) (4*(5* l))))).
have keep i x (sx : measure_support mu x) (hx : (psi @` cell i) (F x)) : P x.
  apply: (@inside x sx); move: hx=> [y cy eqn].
  by exists y; first exact (sub _ _ cy).
apply: (@aer_inward_image_cover R T Y mu mm rad F cf weight wn cw P cp k
  (fun i => scale*q0 i) (fun x => scale*poly (F x)) (K*2^+p) E0 total
  (fun i => psi @` cell i) borel keep).
move=> x.
under eq_bigr do rewrite -mulrA.
by rewrite -mulr_sumr [K*2^+p*(_*_)]mulrCA; exact (ler_wpM2l sn (part2 (into x))).
Qed.

(** Source for [aer_inward_family_charge]: blueprint eq:in:bulksigned.
    Unlike the enlarged balls, the partitioned weights add
    exactly to the bulk weight. This gives coefficient one
    in the estimate of the sum of the tilts. *)
Theorem aer_inward_family_charge :
  exists b : 'I_k -> R,
    (forall i, 0 <= b i /\ int D0 (back (v i)) (b i)) /\
    (\sum_i scale*C*q0 i*b i) <= E0.
Proof.
have [/andP[lp _] _ _ _] := mesh.
have borel i : is_borel_function (back (v i) : Y -> line).
  have [probe _] := aer_inward_signed_compact lp (signed i).1.
  exact (aer_chart_lift_borel chart cq qa (continuous_borel_function probe.1)).
have span i y : 0 <= back (v i) y <= 1.
  case: (pselect (patch y))=> py.
  - by rewrite (aer_chart_lift_on _ _ py); exact (aer_inward_signed_range (signed i).1 _).
  by rewrite (aer_chart_lift_off _ _ py) lexx ler01.
have keep i x (sx : measure_support mu x) (nz : back (v i) (F x) != 0) : P x.
  apply: (@inside x sx); case: (pselect (patch (F x)))=> // out.
  by rewrite (aer_chart_lift_off _ _ out) eqxx in nz.
have bound x : \sum_i scale*C*q0 i*back (v i) (F x) <= 1*(scale*poly (F x)).
  rewrite (part1 scale (into x)) mul1r.
  have nonneg := aer_inward_base_nonnegative dist far (into x).
  exact (ler_wpM2l sn (andP (@aer_inward_split_bounds R p r h f
    (aer_mean_range cut) _ nonneg).2).2).
have [b [all hi]] := @aer_inward_image_sum R T Y mu mm rad F cf weight wn cw P cp k
  (fun i => scale*C*q0 i) (fun x => scale*poly (F x)) 1 E0 total
  (fun i => back (v i)) borel span keep bound.
by exists b; rewrite mul1r in hi.
Qed.
End InwardFamilyEnergy.
