(** OpenAI (2026), Lemma 7.1. The two applications of the interior estimate on an overlap *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitOverlapTwice.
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
Variables (s : int) (d0 : nat) (T : int) (v : coeff) (K : R).
Local Notation auxiliary := (`|s|+d0%:Z+4).
Local Notation cut := (@aer_fit_cut_system R m J v).
Local Notation rows := (#|labels|%:R*(1+eps)).
Hypotheses (bottom : `|s|+2 <= T) (top : s+d0%:Z-2 <= T)
  (ep : 0 <= eps) (smooth : forall j r, W T (c j r) eps)
  (bb : W T b B) (vc : W auxiliary v K).
Local Notation restrict := (@aer_fit_cut_system R m J).
Local Notation sub a f := (fun j k => a j k-f j k).
Local Notation sq z := (mul z z).
Local Notation budget := (@aer_fit_interior_budget R m I B eps (K*K*(K*K))).
Local Notation cost := (@aer_fit_interior_cost R budget d0).

Local Notation fourth z := (sq (sq z)).

Variables (z w y : coeff) (u a e : coeff) (U A D X Y F0 : R).
Local Notation delta := (fun k => u k-a k).
Local Notation overlap r f := (forall j, W s (mul r (mul (f j) u)) Y).
Local Notation price0 := (D*(Y+F0*X)).
Local Notation price1 := (cost.1*price0).
Local Notation price2 := (D*(Y+price1*X)).
Hypotheses (high : `|s| <= s+d0%:Z)
  (zc : W auxiliary z K) (wc : W auxiliary w K) (yc : W auxiliary y K)
  (vz : mul v z = v) (wv : mul w (fourth v) = w) (wz : mul w z = w)
  (yw : mul y w = y)
  (uc : W s u U) (ac : W `|s| a A) (ec : W `|s| e D)
  (invz : mul z (mul a e) = z) (invw : mul w (mul a e) = w)
  (first : W s (mul z delta) X) (second0 : W s (mul w delta) X)
  (xp : 0 <= X) (yp : 0 <= Y) (fp : 0 <= F0).


(** Source for [aer_fit_overlap_twice]: blueprint eq:ce:overlap.
    The first pass bounds a smooth representative by a
    constant times the height tolerance. The second pass
    pairs that bound with the density error, leaving only
    terms of second order. *)
Theorem aer_fit_overlap_twice (f : field) :
  S `|s| f F0 -> overlap z f -> overlap w f ->
  (forall j, mul z (E f j) = zero) ->
  (forall j, mul w (E f j) = zero) ->
  exists g, [ /\ 0 <= cost.1, S (s+d0%:Z) g (cost.1*price2) &
    forall r C0, W auxiliary r C0 -> mul r (fourth y) = r ->
      mul r w = r -> restrict r g = restrict r f ].
Proof.
move=> fc wide inner eq0 eq1.
have [s0 _ _] := @aer_fit_start_margin s d0.
have init : `|s| <= `|s|+2 by rewrite lerDl.
have low := le_trans init s0.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have w0 := aer_fit_wiener_order low (le_refl _) wc.
have dpos := aer_fit_wiener_nonnegative ec.
have p0 : 0 <= price0 := mulr_ge0 dpos (addr_ge0 yp (mulr_ge0 fp xp)).
have f0 j := aer_fit_wiener_order (ler_norm _) (le_refl _) (fc j).
have near j := aer_fit_overlap_mass z0 uc ac ec invz (fc j) first (wide j).
have [g [pos gc same]] := @aer_fit_overlap_gain R m J I source p q c b B eps
  unit small s d0 T v K bottom top ep smooth bb vc f z F0 K price0 zc f0 p0 near vz eq0.
have hit := same w K wc wv wz.
have one j : mul w (f j) = mul w (g j)
  := esym (congr1 (fun h => h j) hit).
have bound j := aer_fit_wiener_order high (le_refl _) (gc j).
have close j := aer_fit_overlap_replace w0 uc ac ec invw (fc j) (bound j)
  (one j) second0 (inner j).
have p2 : 0 <= price2 := mulr_ge0 dpos (addr_ge0 yp
  (mulr_ge0 (mulr_ge0 pos p0) xp)).
exact (@aer_fit_overlap_gain R m J I source p q c b B eps unit small s d0 T
  y K bottom top ep smooth bb yc f w F0 K price2 wc f0 p2 close yw eq1).
Qed.
End FitOverlapTwice.
