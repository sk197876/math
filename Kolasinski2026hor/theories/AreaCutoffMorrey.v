(** MK2, Lemma 7.6. Use Gilbarg and Trudinger (7.42)
    on the compactly supported gradient of the cutoff solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  FiniteCoordinates EuclideanLebesgueHaar RegularityHomColumns RealPower
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevGradientLength
  PotentialMorreyMollification PotentialMorreyHolder PotentialMorreyLocal SobolevClassicalGradient.
From MK2 Require Import AreaCutoffNormLocality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffMorrey.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation C r := [set x : T | NX (x-a) <= r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation ex := (@coordinate_basis R m).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation Z := [the finType of (J * 'I_m)%type].

Theorem mk2_7_6_morrey_supported_gradient (p : R) :
  (0 < m)%N -> m%:R < p ->
  exists Delta : R, 0 < Delta /\ forall r (F : X -> H)
    (D : 'I_m -> 'I_k -> X -> Hom X R^o),
    0 < r ->
    (forall i j, is_norm_class_one_field NX NS setT (fun x => F x (ex i) j) (D i j)) ->
    (forall i j x, ~ B (r/2) x -> D i j x=0) ->
    (forall i j e, L (B (r/2)) p (fun x => D i j x (ex e))) ->
    let L2 x := \sum_(z : Z) `|D z.1.1 z.1.2 x (ex z.2)| in
    L (B (r/2)) p L2 ->
    forall x y, C (r/2) x -> C (r/2) y ->
      NH (F x-F y) <= Delta * real_power (NX (x-y)) (1-m%:R/p) * N (B (r/2)) p L2.
Proof.
move=> hm0 hmP.
have [M [hM hMorrey]] := @gt_7_17_ball_class_one_holder R m p hm0 hmP.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
pose c := (#|J|%:R : R).
exists (1+c*M); split.
  by rewrite ltr_wpDr ?ltr01 ?mulr_ge0 ?ler0n.
move=> r F D hr hD hOff hLp L2 hL2 x y hx hy.
pose U := B (2*r).
pose W := B (r/2).
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have hrB : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
have hWU : W `<=` U by move=> z hz; apply: lt_le_trans hz _; lra.
have hxy (z : T) : C (r/2) z -> B (2*r/2) z.
  move=> hz; change (NX (z-a) < 2*r/2).
  have hz0 : NX (z-a) <= r/2 := hz.
  have e2 : (2:R) * 2^-1 = 1 by rewrite mulfV ?pnatr_eq0.
  have er : (2*r)/2=r by rewrite [2*r]mulrC -mulrA e2 mulr1.
  rewrite er; lra.
pose len i j (z : T) := NX (@gt_classical_gradient R m (D i j) z).
have hSmall i j : L W p (len i j).
  apply: (@gt_sobolev_gradient_length_lp R T m (mu W) (hm W) p (ltW hp))=> e.
  have eqF : (fun z : T => (@gt_classical_gradient R m (D i j) z) e) = (fun z : T => D i j z (ex e)).
    by apply: funext=> z; rewrite /gt_classical_gradient ffunE.
  rewrite eqF; exact (hLp i j e).
have hBig i j : L U p (len i j).
  have h := @gt_7_17_local_class_one_ball_oscillation R m p (2*r) a setT
    (fun z hz => (norm_class_one_zero (hD i j) hz).1)
    (fun z => F z (ex i) j) (D i j) hm0 hmP hrB (fun _ _ => Logic.I) (hD i j).
  exact h.1.
have hL0 z : 0 <= L2 z by apply: sumr_ge0=> v _; exact: normr_ge0.
have hCompare i j : N U p (len i j) <= N W p L2.
  have hE : forall z, U z -> ~ W z -> len i j z=0.
    move=> z _ hz.
    have eZ : @gt_classical_gradient R m (D i j) z=(0:X).
      by apply/ffunP=> l; rewrite /gt_classical_gradient !ffunE (hOff i j z hz) hom_zeroE.
    by rewrite /len eZ inner_norm0.
  rewrite (@mk2_7_6_cutoff_norm_on_support R T Leb hLeb W U (len i j) p (lt_trans ltr01 hp)
    (@gt_ball_lebesgue_measurable R m a (r/2)) hWU (fun z => inner_norm_nonnegative hX _) hE
    (hBig i j) (hSmall i j)).
  apply: (@finite_total_scalar_lp_norm_order R T (mu W) (hm W) p%:E _ _ (hSmall i j) hL2)=> z.
  rewrite !ger0_norm ?inner_norm_nonnegative ?hL0 //.
  rewrite /len -(@inner_norm_topologyE R X _ hX).
  apply: le_trans (EuclideanLebesgueHaar.euclidean_norm_coordinate_sum _) _.
  have eD : L2 z=\sum_(b : J) \sum_(l < m) `|D b.1 b.2 z (ex l)| by rewrite /L2 pair_bigA.
  rewrite eD (bigD1 (i,j)) //=.
  have le : 0 <= \sum_(b : J | b != (i,j)) \sum_(l < m) `|D b.1 b.2 z (ex l)|.
    by apply: sumr_ge0=> b _; apply: sumr_ge0=> l _; exact: normr_ge0.
  have hAdd : (\sum_(l < m) `|D i j z (ex l)|) <=
      (\sum_(l < m) `|D i j z (ex l)|) +
        \sum_(b : J | b != (i,j)) \sum_(l < m) `|D b.1 b.2 z (ex l)| by rewrite lerDl.
  apply: le_trans _ hAdd.
  by apply: ler_sum=> l _; rewrite /gt_classical_gradient ffunE.
have hN0 : 0 <= N W p L2 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm W) _) hL2.
pose b := M*real_power (NX (x-y)) (1-m%:R/p)*N W p L2.
have hb : 0 <= b by rewrite /b !mulr_ge0 ?real_power_nonnegative.
have hEach i j : `|F x (ex i) j-F y (ex i) j| <= b.
  apply: le_trans _ (ler_wpM2l (mulr_ge0 hM (real_power_nonnegative _ _)) (hCompare i j)).
  exact: (@hMorrey a (2*r) setT _ (D i j) hrB (fun _ _ => Logic.I)
    (fun z hz => (norm_class_one_zero (hD i j) hz).1) (hD i j) x y (hxy x hx) (hxy y hy)).
have hSum : NH (F x-F y) <= c*b.
  apply: le_trans (regularity_hom_norm_columns (F x-F y)) _.
  have hCol i : NY ((F x-F y) (ex i)) <= \sum_(j < k) b.
    rewrite -(@inner_norm_topologyE R Y _ hY).
    apply: le_trans (EuclideanLebesgueHaar.euclidean_norm_coordinate_sum _) _.
    by apply: ler_sum=> j _; rewrite -(scaleN1r (F y)) hom_addE hom_scaleE scaleN1r !ffunE; exact (hEach i j).
  have h : (\sum_(i < m) NY ((F x-F y) (ex i))) <= \sum_(i < m) \sum_(j < k) b.
    by apply: ler_sum=> i _; exact (hCol i).
  have eSum : (\sum_(i < m) \sum_(j < k) b)=c*b.
    rewrite /c pair_bigA sumr_const cardT -cardE -mulr_natl; ring.
  by rewrite eSum in h.
apply: le_trans hSum _.
have e : c*b=(c*M)*real_power (NX (x-y)) (1-m%:R/p)*N W p L2 by rewrite /b; ring.
rewrite e.
have hCw : c*M <= 1+c*M by rewrite addrC lerDl ler01.
exact (ler_wpM2r hN0 (ler_wpM2r (real_power_nonnegative _ _) hCw)).
Qed.
End CutoffMorrey.
