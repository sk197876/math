(** OpenAI (2026), Proposition 4.3. Absorption of the errors
    in the Gaussian identity at a contact. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitControl.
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
Local Notation tail := (@aer_gaussian_tail R m (T*s) s).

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
Variables (J C D D0 N k gamma d : R).
Local Notation A := (C+J*D).
Local Notation e := (pow T (-N)).

(** Source for [aer_near_hit_control]: blueprint
    eq:ct:nearhit-bank. The measure on the representatives
    is the sum of the variation of the signed mass, the tilt
    and the curvature term, with the common volume factor. *)
Theorem aer_near_hit_control :
  1 <= T -> 402 <= L T -> 0 <= C -> 32*C <= L T ->
  0 < k -> (2+N+1)/k <= L T -> 0 <= gamma -> gamma <= E (-(k*T)) ->
  0 <= J -> 0 <= D -> 16*(A*Z*5) <= L T ->
  N+1 <= L T -> 4*(D0+m%:R+1+1) <= T ->
  0 <= d -> 0 <= r <= 1 -> E (-T) <= s -> T*s <= r ->
  B one <= d*r^+m*E (D0*T) ->
  compact K -> aer_chart_cutoff x K r f eta df -> (forall y, eta y <= D/r) ->
  C*gamma*U f + J*U eta <= e/4*(g+d).
Proof.
move=> t1 big cn at' kp high gn small jn dn thick large dt dp span low room total ck cut cap.
have sp := lt_le_trans (real_exponential_positive laws _) low.
have rs := le_trans low (le_trans (ler_peMl (ltW sp) t1) room).
have cf := aer_chart_cutoff_continuous cut.
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have kw := aer_gaussian_weight_test x ck cf fo sp.
have ke := aer_gaussian_weight_test x ck (aer_cutoff_envelope cut) eo sp.
have comp (w : X -> line) (cw : continuous w) : continuous (fun y => w (j y)).
  move=> y; exact (@continuous_comp Y X line j w y (@cj y) (@cw (j y))).
have cg := comp _ (@aer_gaussian_kernel_continuous R m x s).
have co := @cst_continuous Y line 1.
have bulk := @aer_near_hit_affine R Y tau cy mt rt _ _ (1+T^+2) tail
  (comp _ kw.1) cg (fun y =>
    @aer_near_hit_bulk_weight R m x T s r K f eta df t1 sp cut (j y)).
have edge := @aer_near_hit_constant R Y tau cy mt rt _ (D*E T*tail)
  (comp _ ke.1) (fun y =>
    @aer_near_hit_edge_weight R m x T s r K f eta df t1 sp room cut D (j y) rs dn (cap _)).
have price := @aer_near_hit_tail R m T A D0 N d r s (B one) t1 big
  (addr_ge0 cn (mulr_ge0 jn dn)) thick large dt dp span low total.
have pg := radon_value_nonnegative mt rt (aer_contact_test cy cg)
  (fun y => ltW (aer_gaussian_positive x m sp (j y))).
have pm := radon_value_nonnegative mt rt (aer_contact_test cy co) (fun _ => ler01).
exact (@aer_near_hit_price R T C J D gamma N k _ _ _ _ _ _ t1 big cn at' kp high
  gn small jn pg pm dp (ltW (aer_gaussian_tail_positive m (T*s) sp)) bulk edge price).
Qed.
End NearHitControl.
