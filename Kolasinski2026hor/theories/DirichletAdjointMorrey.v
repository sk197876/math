(** MK2, Lemma 6.11, p. 19. Apply Gilbarg–Trudinger
    7.26(ii) to the weak first derivatives of the adjoint
    solution. The same estimate on the value gives the
    bounded representative needed for the contraction. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import EuclideanLebesgueHaar GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormTopologyAdapters InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates Hom
  EuclideanBallVolume RegularityHomColumns SubspaceCarrier MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP ConjugateExponents RealPower.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength
  PotentialMorreyWeakBall PotentialMorreyMollification.
From GT2001 Require Import SobolevNormQuotient.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletJetNorms DirichletGradientLength.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletAdjointMorrey.
Variables (R : realType) (m k : nat) (p : R).
Hypotheses (hDim : (0 < m)%N) (hp : m%:R < p).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation e := (@coordinate_basis R m).
Local Notation U := [set x : E | NX (x-(0:E)) < 1].
Local Notation hU := (@gt_ball_norm_domain_interior R m (0:E) 1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Lemma hP : 1 < p.
Proof. apply: le_lt_trans hp; by rewrite ler1n. Qed.
Local Lemma hM : 0 < omega.
Proof. exact: (@euclidean_unit_ball_volumeE R m).2. Qed.
Local Lemma hVol : mu setT=omega%:E.
Proof.
rewrite /measure_restrict setIT.
change (Leb [set x : E | NX (x-(0:E))<1] = omega%:E).
have eU : U=[set x : E | `|x|<1].
  by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
rewrite eU; exact: (@euclidean_unit_ball_volumeE R m).1.
Qed.
Local Notation J0 := [the finType of 'I_k].
Local Notation J1 := [the finType of ('I_m * 'I_k)%type].
Local Notation J2 := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation K := (@mk2_6_11_sobolev_coordinates R m k U hU p).
Local Notation u := (@mk2_6_11_sobolev_value R m k).
Local Notation F := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W := (@mk2_6_11_sobolev_hessian R m k).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation norm v := (\sum_(j : J) N (v j)).
Local Notation q := (finite_conjugate_exponent p).
Local Notation vol r := (omega * r^+m).
Local Notation alpha := (real_power (vol 1) q^-1 / vol (1/2)).
Local Notation beta := ((2 * ((2:R)^+m / (m%:R * omega))) *
  real_power ((m%:R * omega) * (m%:R+(1-m%:R)*q)^-1) q^-1 * real_power 1 (1-m%:R/p)).

Theorem mk2_6_11_adjoint_value_and_gradient_bounded :
  exists C, 0 <= C /\ forall z : V, K z ->
  measure_almost_everywhere mu [set x : E | NY (u z x) <= C*norm z /\ NH (F z x) <= C*norm z].
Proof.
have hHalf : (0 : R) <= 1/2 by rewrite divr_ge0 ?ler01 ?ler0n.
have halpha : 0 <= alpha := divr_ge0 (real_power_nonnegative _ _)
  (mulr_ge0 (ltW hM) (exprn_ge0 _ hHalf)).
have hC0 : 0 <= (2:R)^+m / (m%:R * omega) :=
  divr_ge0 (exprn_ge0 _ (ler0n R 2)) (mulr_ge0 (ler0n R m) (ltW hM)).
have hbeta : 0 <= beta := mulr_ge0
  (mulr_ge0 (mulr_ge0 (ler0n R 2) hC0) (real_power_nonnegative _ _))
  (real_power_nonnegative _ _).
pose c := alpha+beta.
have hc : 0 <= c := addr_ge0 halpha hbeta.
pose c1 := c * (1+m%:R).
have hc1 : 0 <= c1 by rewrite /c1 mulr_ge0 // addr_ge0 ?ler01 ?ler0n.
pose C := (k%:R + (m * k)%:R) * c1.
exists C; split; first by rewrite /C mulr_ge0 // addr_ge0 ?ler0n.
move=> z hz.
have [hV [hF hW]] := @mk2_6_11_sobolev_jet_properties R m k U hU p z hz.
have hRow (w : 'I_m -> X -> R) : (forall i, L (w i)) ->
    N (fun x => NX ([ffun i => w i x] : X)) <= \sum_(i < m) N (w i).
  move=> hw.
  pose P x : X := [ffun i => w i x].
  have hp0 i : (fun x => P x i)=w i by apply: funext=> x; rewrite /P ffunE.
  have hL : L (fun x => NX (P x)).
    by apply: (@gt_sobolev_gradient_length_lp R E m mu hm p (ltW hP))=> i; rewrite hp0; exact: hw.
  have [hD hS] := @mk2_6_11_absolute_coordinate_sum_lp R E [the finType of 'I_m] mu hm p (ltW hP) w hw.
  apply: le_trans _ hS.
  apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ hL hD)=> x.
  rewrite !ger0_norm ?inner_norm_nonnegative ?sumr_ge0 ?normr_ge0 //.
  have h := @euclidean_norm_coordinate_sum R m (P x).
  rewrite inner_norm_topologyE in h.
  apply: le_trans h _; by apply: ler_sum=> i _; rewrite /P ffunE.
have hScalar (f : X -> R) (w : 'I_m -> X -> R) : L f ->
      (forall i, L (w i) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i) f (w i)) ->
    measure_almost_everywhere mu [set x : E | `|f x| <= c*(N f+\sum_(i < m) N (w i))].
  move=> hf hw.
  have h := (@gt_7_26_weak_ball_essential_value_bound R m (0:E) p 1 f w hDim hp ltr01 hf hw).1.
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ h)=> x hx.
  change (`|f x| <= c*(N f+\sum_(i < m) N (w i))).
  apply: le_trans hx _.
  have hS : 0 <= \sum_(i < m) N (w i).
    by apply: sumr_ge0=> i _; exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) (hw i).1).
  have hNF := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) hf.
  have hA0 : alpha <= c by rewrite /c lerDl hbeta.
  have hB0 : beta <= c by rewrite /c lerDr halpha.
  rewrite mulrDr.
  have hRowB := @hRow w (fun i => (hw i).1).
  have hA1 := @ler_wpM2r R (N f) hNF alpha c hA0.
  have hB1 := @ler_wpM2r R (\sum_(i < m) N (w i)) hS beta c hB0.
  exact: (lerD hA1 (le_trans (ler_wpM2l hbeta hRowB) hB1)).
have hN : forall j : J, 0 <= N (z j).
  by move=> j; exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E)
    (dirichlet_coordinate_lp hz j)).
have hPart j : N (z j) <= norm z.
  rewrite (bigD1 j) //= lerDl.
  by apply: sumr_ge0=> i _; exact: hN.
have hValPart j : N (fun x => u z x j) <= norm z.
  have e0 : (fun x => u z x j)=z (inl j) by apply: funext=> x; rewrite /u ffunE.
  by rewrite e0; exact: hPart.
have hGradPart i j : N (fun x => F z x (e i) j) <= norm z.
  have e0 : (fun x => F z x (e i) j)=z (inr (inl (i,j))).
    by apply: funext=> x; rewrite mk2_6_11_sobolev_gradient_entry.
  by rewrite e0; exact: hPart.
have hHessPart i l j : N (W z i l j) <= norm z := hPart (inr (inr (i,l,j))).
have hSimple (f : X -> R) (w : 'I_m -> X -> R) :
  L f -> (forall i, L (w i) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i) f (w i)) ->
  N f <= norm z -> (forall i, N (w i) <= norm z) ->
  measure_almost_everywhere mu [set x : E | `|f x| <= c1*norm z].
  move=> hf hw hB0 hB1.
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ (@hScalar f w hf hw))=> x hx.
  apply: le_trans hx _.
  rewrite /c1 -mulrA; apply: (@ler_wpM2l R c hc).
  have e0 : m%:R * norm z = \sum_(i : 'I_m) norm z.
    by rewrite sumr_const card_ord mulr_natl.
  rewrite mulrDl mul1r e0.
  apply: lerD hB0 _; by apply: ler_sum=> i _; exact: hB1.
have hVal j := @hSimple (fun x => u z x j) (fun i x => F z x (e i) j)
  (hV j).1 (fun i => hF i j) (hValPart j) (fun i => hGradPart i j).
have hGrad (q : J1) := @hSimple (fun x => F z x (e q.1) q.2) (fun i => W z i q.1 q.2)
  (hF q.1 q.2).1 (fun i => hW i q.1 q.2) (hGradPart q.1 q.2) (fun i => hHessPart i q.1 q.2).
have hValAll := @measure_almost_everywhere_countable R E 'I_k mu hm setT
  (fun j => [set x : E | `|u z x j| <= c1*norm z])
  (finite_set_countable (@finite_finset J0 setT)) (fun j _ => hVal j).
have hGradAll := @measure_almost_everywhere_countable R E [the choiceType of ('I_m * 'I_k)%type] mu hm setT
  (fun q : J1 => [set x : E | `|F z x (e q.1) q.2| <= c1*norm z])
  (finite_set_countable (@finite_finset J1 setT)) (fun q _ => hGrad q).
have hBoth := @measure_almost_everywhere_and R E mu hm _ _ hValAll hGradAll.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hBoth)=> x [hv hg].
have hNX : 0 <= norm z by apply: sumr_ge0=> i _; exact: hN.
have hCV : k%:R * (c1*norm z) <= C*norm z.
  rewrite /C -mulrA; apply: (@ler_wpM2r R (c1 * norm z) (mulr_ge0 hc1 hNX)).
  by rewrite lerDl ler0n.
have hC1 : (m * k)%:R * (c1*norm z) <= C*norm z.
  rewrite /C -mulrA; apply: (@ler_wpM2r R (c1 * norm z) (mulr_ge0 hc1 hNX)).
  by rewrite lerDr ler0n.
split.
- apply: le_trans _ hCV.
  have h := @euclidean_norm_coordinate_sum R k (u z x).
  rewrite inner_norm_topologyE in h.
  apply: le_trans h _.
  have e0 : k%:R * (c1*norm z) = \sum_(j < k) (c1*norm z).
    by rewrite sumr_const card_ord mulr_natl.
  rewrite e0.
  by apply: ler_sum=> j _; exact: (hv j Logic.I).
apply: le_trans _ hC1.
apply: le_trans (@regularity_hom_norm_columns R m k (F z x)) _.
have h : (\sum_(i < m) NY (F z x (e i))) <=
    \sum_(i < m) \sum_(j < k) `|F z x (e i) j|.
  apply: ler_sum=> i _.
  have hC := @euclidean_norm_coordinate_sum R k (F z x (e i)).
  by rewrite inner_norm_topologyE in hC.
apply: le_trans h _.
have e0 : (m * k)%:R * (c1*norm z) = \sum_(j : J1) (c1*norm z).
  by rewrite sumr_const card_prod !card_ord mulr_natl.
rewrite pair_bigA e0.
by apply: ler_sum=> q _; exact: (hg q Logic.I).
Qed.
End DirichletAdjointMorrey.
