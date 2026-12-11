(** Federer (1969), 4.5.6, p. 479. A relative perimeter lower bound
    for balls in which both portions have fixed positive volume
    fractions. The translation argument includes dimension one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormMetric NormOpenDomainLaws NormLinearDomainLaws
  RealNormUP HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  MetricClosedBalls MetricDensities MeasureUP MeasureBasic MeasureFiniteClosure
  RadonMeasureUP CurrentBoundary CurrentIntegrationCriterion
  CurrentAmbientVariation EuclideanCharacteristicCurrent
  SubgraphCoreRelativeBallGeometry SubgraphCoreLensOverlap
  SubgraphCoreTranslationFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreRelativePerimeter.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation rep d :=
  (@is_integration_representable_current R h2 n d Full hFull).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation B a r := ([set x : XT | NX (x - a) < r]).

Variable E : set X.
Hypothesis hEmeas : measure_measurable L E.
Local Notation T := (Char E hEmeas).
Hypothesis hB : rep m (bd T).
Local Notation perimeter := (@current_ambient_variation R h2 n m (bd T) hB).

(** Source for [subgraph_core_relative_perimeter_fraction]: the step
    deducing a perimeter bound from relative volume fractions in
    Federer 4.5.6, p. 479. Translation gives the constant
    alpha(n) q^2 / 2^{n+1} and permits the threefold ball. *)
Theorem subgraph_core_relative_perimeter_fraction (a : X) r q :
  0 < r -> 0 < q ->
  ((q * (alpha * r^+n))%R%:E <= L (B a r `&` E))%E ->
  ((q * (alpha * r^+n))%R%:E <= L (B a r `&` ~` E))%E ->
  (((alpha * q^+2 / (2 * 2^+n)) * r^+m)%R%:E <= perimeter (B a (3 * r)%R))%E.
Proof.
move=> hr hq hLeft hRight.
pose A := B a r `&` E.
pose D := B a r `&` ~` E.
pose K := B (0 : X) (r+r).
pose V := alpha * r^+n.
pose V2 := alpha * (r+r)^+n.
have h2r : 0 < r+r by lra.
have hV : 0 < V := metric_ball_density_denominator_positive n hr.
have hV2 : 0 < V2 := metric_ball_density_denominator_positive n h2r.
have hOpenL b s := @euclidean_distribution_measure_open R n (B b s)
  (@subgraph_core_norm_ball_open R n b s).
have hA := measure_measurable_intersection hm (hOpenL a r) hEmeas.
have hD := measure_measurable_intersection hm (hOpenL a r)
  (measure_measurable_complement hEmeas).
have hK := hOpenL (0 : X) (r+r).
have eV : L (B a r) = V%:E := @subgraph_core_norm_ball_volume R n a r hr.
have eV2 : L K = V2%:E := @subgraph_core_norm_ball_volume R n (0 : X) (r+r) h2r.
have hMass (J : set X) : J `<=` B a r -> L J = (fine (L J))%:E.
  move=> hJ; apply / esym / fineK.
  have hSmall := measure_mono hm hJ.
  rewrite eV in hSmall.
  by rewrite (ge0_fin_numE (measure_nonnegative hm _))
    (le_lt_trans hSmall (ltry _)).
have eA := hMass A (fun x hx => hx.1).
have eD := hMass D (fun x hx => hx.1).
have hDiff x y : A x -> D y -> K (y-x).
  move=> [hx _] [hy _].
  change (is_true (NX (x-a) < r)) in hx.
  change (is_true (NX (y-a) < r)) in hy.
  change (is_true (NX (y-x-0) < r+r)); rewrite subr0.
  have e : y-x = (y-a)-(x-a) by rewrite opprB addrA subrK.
  rewrite e.
  apply: le_lt_trans (real_seminorm_triangle hNX.1 (y-a) (-(x-a))) _.
  rewrite inner_normN; lra.
pose P := perimeter (B a (3 * r)).
have [hPM hPR] := @current_ambient_variation_laws R h2 n m (bd T) hB.
have hPFin : (P < +oo)%E.
  have hCompact := @euclidean_norm_closed_ball_compact R n a (3 * r).
  apply: le_lt_trans _ (radon_compact_finite hPR hCompact).
  apply: (measure_mono hPM); rewrite euclidean_norm_closed_ballE.
  by move=> x hx; exact: ltW hx.
pose p := fine P.
have eP : P = p%:E.
  apply / esym / fineK.
  by rewrite (ge0_fin_numE (measure_nonnegative hPM _)) hPFin.
have hCap z : K z ->
    (L [set x | A x /\ D (x+z)%R] <= ((r+r) * p)%R%:E)%E.
  move=> hz.
  have hZ : NX z < r+r by move: hz; rewrite /K /= subr0.
  have h := @subgraph_core_convex_translation_overlap R h2 m E hEmeas hB
    (B a r) z (r+r) (@subgraph_core_norm_ball_open R n a r)
    (@norm_open_ball_convex R X NX hNX a r) h2r (ltW hZ).
  have hInc : B a r `<=` B a (3 * r).
    move=> x hx; have h3 : r < 3 * r by lra.
    exact: lt_trans hx h3.
  have hEpos : (0 <= (r+r)%R%:E)%E by rewrite lee_fin ltW.
  have hUpper := le_trans h (lee_wpmul2l hEpos (measure_mono hPM hInc)).
  fold P in hUpper.
  rewrite eP -EFinM in hUpper.
  apply: le_trans _ hUpper; apply: (measure_mono hm) => x [[hx he] [hy hd]].
  by split=> //; split=> //; left.
have hProd := @subgraph_core_translation_fubini_bound R n A D K
  (fine (L A)) (fine (L D)) V2 ((r+r) * p) hA hD hK eA eD eV2 hDiff hCap.
change (is_true ((q * V)%R%:E <= L A)%E) in hLeft.
change (is_true ((q * V)%R%:E <= L D)%E) in hRight.
rewrite eA lee_fin in hLeft; rewrite eD lee_fin in hRight.
rewrite eA eD eV2 -!EFinM lee_fin in hProd.
have hFrac : 0 <= q * V := mulr_ge0 (ltW hq) (ltW hV).
have hApos : 0 <= fine (L A) := le_trans hFrac hLeft.
have hLower : (q * V) * (q * V) <= ((r+r) * p) * V2.
  apply: le_trans _ hProd.
  exact: le_trans (ler_wpM2r hFrac hLeft) (ler_wpM2l hApos hRight).
change (is_true (((alpha * q^+2 / (2 * 2^+n)) * r^+m)%R%:E <= P)%E).
rewrite eP lee_fin.
have hFactor : 0 < (r+r) * V2 := mulr_gt0 h2r hV2.
rewrite -(ler_pM2r hFactor).
have eUpper : p * ((r+r) * V2) = ((r+r) * p) * V2 by ring.
have eS : r+r = 2 * r by ring.
have eScale : V2 = (2:R)^+n * V.
  by rewrite /V2 /V eS exprMn mulrCA.
have eLower : ((alpha * q^+2 / (2 * 2^+n)) * r^+m) * ((r+r) * V2) =
    (q * V) * (q * V).
  rewrite eS eScale /V [r^+n]exprS expr2.
  by field; rewrite ?mulf_neq0 ?expf_neq0 ?pnatr_eq0.
by rewrite eLower eUpper.
Qed.

(** Source for [subgraph_core_relative_perimeter]: the perimeter
    bound of Federer 4.5.6, p. 479, specialized to a quarter of the
    ball in each portion. *)
Corollary subgraph_core_relative_perimeter (a : X) r : 0 < r ->
  (((alpha * r^+n) / 4)%R%:E <= L (B a r `&` E))%E ->
  (((alpha * r^+n) / 4)%R%:E <= L (B a r `&` ~` E))%E ->
  (((alpha / (32 * 2^+n)) * r^+m)%R%:E <= perimeter (B a (3 * r)%R))%E.
Proof.
move=> hr hA hD.
have hq : (0 < 1 / 4 :> R) by rewrite divr_gt0 ?ltr0n.
have e : (1 / 4) * (alpha * r^+n) = (alpha * r^+n) / 4 by ring.
have h := @subgraph_core_relative_perimeter_fraction a r (1 / 4) hr hq.
rewrite e in h.
have eC : (alpha * (1 / 4)^+2 / (2 * 2^+n)) = alpha / (32 * 2^+n).
  by rewrite expr2; field; rewrite ?mulf_neq0 ?expf_neq0 ?pnatr_eq0.
by rewrite eC in h; exact: h hA hD.
Qed.

End SubgraphCoreRelativePerimeter.
