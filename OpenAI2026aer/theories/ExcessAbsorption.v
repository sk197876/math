(** OpenAI (2026), Lemma 5.2. Absorption down to the bottom. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealMetricBackground
  InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope GaussianKernel GaussianField GaussianCutoff GaussianTail
  NearHitDecay NearHitTail NearHitMoments GaussianProbes NearHitIntegration NearHitPrice ContactProbability
  GaussianDivergence.
From Federer Require Import MeasureUP RadonMeasureUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.

From OpenAI2026aer Require Import ExcessTailWeight ExcessIntegration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessAbsorption.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable m : nat.
Local Notation V := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (T s r : R) (K : set X) (f eta : X -> R)
  (df : V -> Hom V R^o).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation W := (aer_gaussian_weight x s).
Local Notation tail := ((5*2^+m)*E (-(T^+2/8))).

Local Notation line := (real_line_metric R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2*pi) (-(m%:R/2))).
Variables (Y : metricType R) (j : Y -> X) (tau : set Y -> \bar R).
Hypotheses (cy : compact (@setT Y)) (cj : continuous j)
  (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation B := (radon_value tau).
Local Notation one := (fun _ : Y => (1 : R)).
Local Notation U w := (B (fun y => W w (j y))).
Local Notation g := (B (fun y => G (j y))).
Variables J C D e d : R.
Local Notation G2 := (@aer_gaussian R X x (2*s) m).
Local Notation g2 := (B (fun y => G2 (j y))).

(** Source for [aer_excess_absorption]: blueprint eq:ex:bank.
    The doubled average is bounded even when the current
    scale has no lower bound in terms of T. *)
Theorem aer_excess_absorption :
    0 <= T -> 0 < s -> T*s <= r ->
    compact K -> aer_chart_cutoff x K r f eta df -> (forall y, eta y <= D) ->
    0 <= C -> 0 <= J -> 0 <= D -> C*(1+T^+2) <= e/4 ->
    (C+J*D)*tail <= e/4*d -> g2 <= 1 ->
    C*U f + J*U eta <= e/4*(g+d).
Proof.
move=> tn sp room ck cut cap cn jn dn small far high.
have cf := aer_chart_cutoff_continuous cut.
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have kw := aer_gaussian_weight_test x ck cf fo sp.
have ke := aer_gaussian_weight_test x ck (aer_cutoff_envelope cut) eo sp.
have comp (w : X -> line) (cw : continuous w) : continuous (fun y => w (j y)).
  move=> y; exact (@continuous_comp Y X line j w y (@cj y) (@cw (j y))).
have cg := comp _ (@aer_gaussian_kernel_continuous R m x s).
have cg2 := comp _ (@aer_gaussian_kernel_continuous R m x (2*s)).
have bulk := @aer_excess_pair R Y tau cy mt rt _ _ _ (1+T^+2) tail
  (comp _ kw.1) cg cg2 (fun y => ltac:(apply: (le_trans
    (@aer_excess_bulk R m x T s r K f eta df tn sp cut (j y)));
    rewrite lerD2r; apply: (ler_wpM2l (addr_ge0 ler01 (sqr_ge0 T)));
    exact (ler_piMl (ltW (aer_gaussian_positive x m sp _))
      (andP (aer_cutoff_values cut _)).2))).
have edge := @aer_excess_linear R Y tau cy mt rt _ _ (D*tail)
  (comp _ ke.1) cg2 (fun y => ltac:(rewrite -mulrA;
    exact (@aer_excess_edge R m x T s r K f eta df tn sp room cut D (j y) dn (cap _)))).
have pg := radon_value_nonnegative mt rt (aer_contact_test cy cg)
  (fun y => ltW (aer_gaussian_positive x m sp (j y))).
have np := mulr_ge0 (addr_ge0 cn (mulr_ge0 jn dn))
  (mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 m (ler0n R 2)))
    (ltW (real_exponential_positive laws (-(T^+2/8))))).
have pay := ler_wpM2l np high.
rewrite mulr1 in pay.
apply: (le_trans (lerD (ler_wpM2l cn bulk) (ler_wpM2l jn edge))).
have cost := lerD (ler_wpM2r pg small) (le_trans pay far).
by rewrite [e/4*(g+d)]mulrDr; apply: (le_trans _ cost); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessAbsorption.
