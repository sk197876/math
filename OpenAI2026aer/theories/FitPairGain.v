(** OpenAI (2026), Lemma 7.1. Two interior estimates on nested comparison balls *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal
  FitLevel FitRows FitBootstrap FitEllipticMap FitSystemInterior FitHomogeneous FitRepair
  FitAbsorb FitInnerEquation FitApproximation FitImprove FitOverlapMass FitOverlapGain.
From OpenAI2026aer Require Import FitOverlapTwice FitConcentric FitCutoffs FitRelations
  FitOrders FitPairLocalization.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairGain.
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
Local Notation cst := (@aer_fit_constant R m).
Local Notation lap := (@aer_fit_laplacian R m).
Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation G := (@aer_fit_second_order R m J I source p q c).
Variables (b : coeff) (B eps : R).
Local Notation H := ((1+m%:R)^+2*(1+B)+1).
Local Notation price := (#|I|%:R*eps).
Hypotheses (unit : b 0 = 1) (small : H*price <= 1/2).
Local Notation labels := ([the finType of ('I_m+I)%type]).
Local Notation alpha := (@aer_fit_principal_source m J I source).
Local Notation beta := (@aer_fit_principal_index m J I).
Local Notation gamma := (@aer_fit_principal_coefficient R m J I c).
Local Notation P := (@aer_fit_second_order R m J labels alpha (beta p) (beta q) gamma).
Local Notation E := (@aer_fit_elliptic R m J I source p q c).

Variable j : nat.
Local Notation T := j%:Z.
Local Notation n := (@aer_fit_gain_order m j).
Local Notation Q := ((m+2)%:Z).
Local Notation s := (-Q).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Variables (rho : R) (cuts : nat -> coeff).
Local Notation auxiliary := (`|s|+n%:Z+4).
Local Notation z := (cuts 56%N).
Local Notation v := (cuts 48%N).
Local Notation w0 := (cuts 40%N).
Local Notation y := (cuts 32%N).
Local Notation r := (cuts 16%N).
Local Notation bigZ := (cuts 88%N).
Local Notation square k := (mul k k).
Local Notation fourth k := (square (square k)).
Local Notation budget := (@aer_fit_interior_budget R m I B eps (B*B*(B*B))).
Local Notation cost := (@aer_fit_interior_cost R budget n).
Local Notation restrict := (@aer_fit_cut_system R m J).
Variables (u a e : coeff) (U A D X Y F0 : R).
Local Notation delta := (fun k => u k-a k).
Local Notation overlap r0 f := (forall i, W s (mul r0 (mul (f i) u)) Y).
Local Notation price0 := (D*(Y+F0*(B*X))).
Local Notation price1 := (cost.1*price0).
Local Notation price2 := (D*(Y+price1*(B*X))).
Hypotheses (order : (m+4 <= j)%N) (rp : 0 < rho)
  (family : @aer_fit_cutoffs R m d0 rho cuts b B)
  (ep : 0 <= eps) (smooth : forall i k, W T (c i k) eps)
  (uc : W s u U) (ac : W Q a A) (ec : W Q e D)
  (inv : mul bigZ (mul a e) = bigZ)
  (gap : W s (mul bigZ delta) X)
  (yp : 0 <= Y) (fp : 0 <= F0).


(** Source for [aer_fit_pair_gain]: blueprint eq:ce:overlap.
    The first interior estimate makes the difference first
    order in the height. The second then gives a quadratic
    bound since the error from the density is a product. *)
Theorem aer_fit_pair_gain (f : field) :
  S Q f F0 -> overlap z f -> overlap w0 f ->
  (forall i, mul z (E f i) = zero) ->
  (forall i, mul w0 (E f i) = zero) ->
  exists g, [ /\ 0 <= cost.1, S (T+2) g (cost.1*price2) &
    restrict r g = restrict r f ].
Proof.
move=> fc wide inner eq0 eq1.
have [bot ord hi aux [_ cap]] := @aer_fit_orders m j order.
have norm : `|s| = Q by rewrite normrN ger0_norm.
have under := @aer_fit_cutoff_under R m d0 rho cuts b B family.
have prod := @aer_fit_cutoff_product R m d0 rho rp cuts b B family.
have cut := @aer_fit_cutoff_band R m d0 rho cuts b B family.
have second := @aer_fit_cutoff_square R m d0 rho cuts b B family.
have low : `|s| <= T by apply: le_trans _ bot; rewrite lerDl.
have top : s+n%:Z-2 <= T by rewrite ord addrK.
have high : `|s| <= s+n%:Z by rewrite ord; apply: le_trans low _; rewrite lerDl.
have low1 : T <= d0%:Z by apply: le_trans _ cap; rewrite lerDl.
have low2 := le_trans low low1.
have bb := aer_fit_wiener_order low1 (le_refl _) (aer_fit_cutoff_bump family).
have nested i k (ik : (i < k < 128)%N) : mul (cuts i) (fourth (cuts k)) = cuts i.
  have [lt lk] := andP ik.
  apply: (aer_fit_band_nested (@cut i (ltn_trans lt lk))
    (aer_fit_band_square (@second k lk))).
  by rewrite ler_pM2r // ler_nat.
have local := @aer_fit_pair_localization R m s bigZ u a e B U A D
  (@under 88%N _ isT low2).1 uc (ltac:(by rewrite norm)) (ltac:(by rewrite norm)) inv.
have [invz first] := @local z B X (@under 56%N _ isT low2).1 (@prod 56%N 88%N isT).1 gap.
have [invw second0] := @local w0 B X (@under 40%N _ isT low2).1 (@prod 40%N 88%N isT).1 gap.
have ac0 : W `|s| a A by rewrite norm.
have ec0 : W `|s| e D by rewrite norm.
have fc0 : S `|s| f F0 by rewrite norm.
have [g [pos gc same]] := @aer_fit_overlap_twice R m J I source p q c b B eps
  unit small s n T v B bot top ep smooth bb (@under 48%N _ isT aux).1
  z w0 y u a e U A D (B*X) Y F0 high (@under 56%N _ isT aux).1
  (@under 40%N _ isT aux).1 (@under 32%N _ isT aux).1 (@prod 48%N 56%N isT).1
  (nested 40%N 48%N isT) (@prod 40%N 56%N isT).1 (@prod 32%N 40%N isT).1
  uc ac0 ec0 invz invw first second0 (aer_fit_wiener_nonnegative first)
  yp fp f fc0 wide inner eq0 eq1.
rewrite ord in gc; exists g; split=> //.
exact (same r B (@under 16%N _ isT aux).1 (nested 16%N 32%N isT) (@prod 16%N 40%N isT).1).
Qed.
End FitPairGain.
