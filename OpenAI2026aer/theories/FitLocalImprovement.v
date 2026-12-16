(** OpenAI (2026), Lemma 7.1. One improvement step in the scaled ball *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitMomentTensor
  FitJacobi FitJacobiExpansion FitMomentOperator FitResolvent FitEllipticMap FitSystemInterior
  FitRows FitBootstrap FitHomogeneous FitApproximation.
From OpenAI2026aer Require Import FitProjected FitDensityRule FitProjectedMass FitProjectedFlux
  FitFields FitProjectedData.
From OpenAI2026aer Require Import FitProjectedPair FitPairFlux.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import FitCharacter FitEvaluation FitRecovery FitPairSolution FitPairAnchor.
From OpenAI2026aer Require Import FitMatrix FitMetric FitGraphJets FitGraphOperator FitDrift
  FitGraphSecant FitGraphFlux FitMinimalEquation FitConjugate FitStar FitRealIteration
  FitPairPrepare FitUpdateStep FitLinearResidual.
From OpenAI2026aer Require Import FitAnalyticStep FitChoice FitSmallGraph FitConcentric
  FitCutoffs FitRelations FitOrders.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLocalImprovement.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Variable l : nat.
Local Notation J := [the finType of 'I_l].
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).

Local Notation tensor := (J -> 'I_m -> 'I_m -> coeff).
Local Notation plust a b := (fun r i j => add (a r i j) (b r i j)).
Local Notation plusf a b := (fun r i => add (a r i) (b r i)).

Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation cst := (@aer_fit_constant R m).

Variable j : nat.
Local Notation T := j%:Z.
Local Notation top := (T+1).
Local Notation Q := ((m+2)%:Z).
Local Notation s := (-Q).
Local Notation n := (@aer_fit_gain_order m j).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Local Notation auxiliary := (`|s|+n%:Z+4).
Local Notation high := (`|s|+n.+1%:Z+4).
Variables (B A inner eps alpha : R).
Local Notation sizes := (@aer_fit_pair_cost R m l eps n B B A).
Local Notation reciprocal := (2*(2*B/inner)).
Local Notation L0 := (B*sizes.1.2).
Local Notation loss := (B*B*(M*(A+2*L0))).


(** Source for [aer_fit_improvement_cost]: blueprint eq:ce:moment.
    The price of the change of graph depends on the
    dimensions and the bounds fixed before choosing the
    amplitude. *)
Definition aer_fit_improvement_cost := @aer_fit_update_cost R m l alpha n.+1 B B
  sizes.2.1 reciprocal eps loss sizes.1.1 sizes.1.2 sizes.2.2 A B.
Local Notation update := aer_fit_improvement_cost.

Variables (limit rho : R) (cuts : nat -> coeff) (b : coeff).
Local Notation z := (cuts 112%N).
Local Notation w0 := (cuts 108%N).
Local Notation eta := (cuts 104%N).
Local Notation v := (cuts 100%N).
Local Notation x := (cuts 96%N).
Local Notation v0 := (cuts 92%N).
Local Notation x0 := (cuts 88%N).
Local Notation rad i := (((i:nat)%:R:R)*rho).
Local Notation fourth b := (sq (sq b)).
Local Notation local0 := (@aer_fit_cutoffs R m d0 rho cuts b B).
Local Notation small := (@aer_fit_parameters R m l T n B A inner eps limit alpha).
Local Notation NO := (inner_norm (@euclidean_inner_productP R m)).
Local Notation V := (@aer_fit_function R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation K := (@aer_fit_secant_size R m l).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation add0 f g := (fun r k => f r k+g r k).
Local Notation P1 := (@aer_fit_nonlinear R m l).
Local Notation metric := (@aer_fit_metric R m l).
Variables (G : base) (f : field) (data : @aer_fit_fields R m l) (a : R).
Local Notation Z := (@aer_fit_graph_flux R m l f G).
Local Notation slope := (@aer_fit_slope R m l f).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation u := (aer_fit_field_mass data).
Local Notation U := (aer_fit_field_height data).
Local Notation delta := (M*(l%:R*(alpha*alpha)*2)).
Hypotheses (order : (m+4 <= j)%N) (rp : 0 < rho) (rad0 : rad 128%N <= 1)
  (ap : 0 <= A) (params : small) (family : local0)
  (amp : 0 <= a <= 1) (tiny : 0 <= a <= limit)
  (room : alpha/2+update.1*a <= alpha)
  (prior : S (top+2) f (alpha/2)) (rf : real f)
  (gf : metric (T+2) slope G alpha)
  (old : forall r, mul (fourth x0) (P1 f G r) = zero)
  (main : @aer_fit_projected_data R m l data Z slope G z a A)
  (lower : inner <= N (mul x u 0))
  (ru : star u = u) (rh : real U).

(** Source for [aer_fit_local_improvement]: blueprint eq:ce:moment.
    Use concentric balls for the projected equations,
    division, the linear correction and the final
    nonlinear correction. The last ball contains the
    ball of radius eighty used in the induction. *)
Theorem aer_fit_local_improvement :
  exists c D0 mass e, [ /\ S (top+2) c (update.1*a), real c,
    metric top (@aer_fit_slope R m l (add0 f c)) D0 alpha,
    S (top+2) (add0 f c) alpha &
    [ /\ (forall r, mul (fourth x0) (P1 (add0 f c) D0 r) = zero),
        (forall r, W s (mul x0 (sub (U r) (mul (c r) u))) (update.2*a^+2)),
        W top mass sizes.1.1, W top e reciprocal &
        W s (mul x0 (sub u mass)) (B*sizes.1.2*a) /\
        mul x0 (mul mass e) = x0 ] ].
Proof.
have [bot ord hi aux [lo cap]] := @aer_fit_orders m j order.
have tp : 0 <= T by [].
have bp := ltW (aer_fit_cutoff_price family).
have up := ltW (andP (aer_fit_slope_small params)).1.
have half : alpha/2 <= alpha by lra.
have fc r := aer_fit_wiener_order (le_refl _) half (prior r).
have [gf0 db zb lim] := @aer_fit_small_coefficients R m l T n B A inner eps limit
  alpha f tp params fc G gf.
have [gb close0 _] := gf.
have low : `|s| <= T+2.
  apply: le_trans (_ : `|s| <= `|s|+2) _; first by rewrite lerDl.
  apply: le_trans bot _; by rewrite lerDl.
have close i k := aer_fit_wiener_order low (le_refl _) (close0 i k).
have pos := addr_ge0 tp (isT : (0:int) <= 1).
have kp : 0 <= K alpha by rewrite /K addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n.
have low1 : T <= d0%:Z by apply: le_trans _ cap; rewrite lerDl.
have low2 : top <= d0%:Z by apply: le_trans _ cap; rewrite lerD2l.
have low3 := le_trans lo low1.
have high0 : high <= d0%:Z by rewrite hi.
have under := @aer_fit_cutoff_under R m d0 rho cuts b B family.
have prod := @aer_fit_cutoff_product R m d0 rho rp cuts b B family.
have off := @aer_fit_cutoff_off R m d0 rho rp cuts b B family.
have bc := aer_fit_cutoff_bump family.
have bb := aer_fit_wiener_order low1 (le_refl _) bc.
have bb1 := aer_fit_wiener_order low2 (le_refl _) bc.
have zc := (@under 112%N _ isT aux).1.
have wc := (@under 108%N _ isT aux).1.
have wc1 := (@under 108%N _ isT low2).1.
have ec := (@under 104%N _ isT low3).1.
have e2 := (@under 104%N _ isT cap).2.
have vc := (@under 100%N _ isT cap).1.
have xc := (@under 96%N _ isT cap).1.
have xa := (@under 96%N _ isT aux).1.
have v0c := (@under 92%N _ isT high0).1.
have x0c := (@under 88%N _ isT high0).1.
have x0t := (@under 88%N _ isT low2).1.
have x0a := (@under 88%N _ isT aux).1.
have x0r := aer_fit_band_real (@aer_fit_cutoff_band R m d0 rho cuts b B family 88%N isT).
have one : rad 101%N <= 1 by apply: le_trans _ rad0; rewrite ler_pM2r // ler_nat.
have support y (cy : cube y) (nz : V v y != 0) : NO y <= rad 101%N.
  exact (ltW (aer_fit_band_inside
    (@aer_fit_cutoff_band R m d0 rho cuts b B family 100%N isT) cy nz)).
have plateau y (ly : NO y <= rad 101%N) : V (sq eta) y = 1.
  apply: (aer_fit_band_one (@aer_fit_cutoff_square R m d0 rho cuts b B family 104%N isT)).
  by apply: le_trans ly _; rewrite ler_pM2r // ler_nat.
have [ep sm1 sm lp anchor sp inv dc drift secant] := params.
have [off1 off2 off4] := @off 112%N isT.
have [v0b _ _] := @off 92%N isT.
have [_ _ offx] := @off 88%N isT.
exact (@aer_fit_analytic_step R m l G f T eps n B B A b z data a bot (ltW ep)
  bp gb db zb ord (aer_fit_cutoff_bump_unit family) bb zc sm1 sm off2 ap amp main
  w0 B delta wc (@prod 108%N 112%N isT).2 (andP lim).1 close eta v x inner
  (rad 101%N) limit anchor tiny lim ec (@prod 104%N 108%N isT).1
  (@prod 104%N 112%N isT).1 e2 vc xc (@prod 96%N 108%N isT).1
  (@prod 96%N 112%N isT).1 (@prod 96%N 112%N isT).2 xa one support plateau
  (@prod 96%N 100%N isT).1 lower alpha (alpha/2) v0 x0 pos kp secant prior
  fc rf gf0 bb1 up (aer_fit_cutoff_bump_real family) inv room wc1 v0c v0b
  (@prod 92%N 96%N isT).2 x0c x0t x0a (@prod 88%N 92%N isT).1
  (@prod 88%N 100%N isT).1 (@prod 88%N 112%N isT).2 x0r offx old ru rh).
Qed.
End FitLocalImprovement.
