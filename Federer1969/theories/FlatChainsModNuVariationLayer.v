(** Federer (1969), 4.2.26, p. 427: the identity
      int u d||R_i|| = int r d(u_# ||R_i||) r = b g_i(b) - int_a^b g_i dL^1
    obtained by "we apply 2.4.18, 2.6.7 with alpha = L^1 restricted
    {r: r >= a} and beta = u_# ||R_i||".  The file proves it for an
    arbitrary Radon measure mu (in place of ||R_i||) carried by a compact
    set S on which a < w < b, w continuous (in place of u):
    [nu_layer_formula].  Here g(r) = mu{x: w(x) <= r} and alpha is L^1
    restricted to the segment [a,b]; on the half-line {r: r <= b} this
    agrees with Federer's L^1 restricted {r: r >= a}, and only these
    values enter 2.6.7.  The integral over [a,b) is the zero-extension
    integral of 2.6.7 (library [left_half_open_integrand]). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal ring.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureSplit MeasureNullModification MeasurePushforward MeasureRestriction
  MeasureAlmostUP RadonMeasureUP RadonBorelRegularity ProperMapUP
  CompactPushforwardSupport SubtypeCompactHausdorff IsotropyGroupTopology
  RadonCarriedProperPushforward CountableLocalFiniteMetricRadon TopologicalBorel
  BorelRegularRestriction LebesgueScalarMeasure PartialFunctionUP
  PartialFunctionPrecomposition MeasurableGraphEquivalence MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits
  CharacteristicFunctionUP MeasureCharacteristicIntegral
  ContinuousRealIntegrandMeasurable PushforwardIntegral CumulativeFunctionPairUP
  CumulativeIntegrationByParts RadonCumulativeIntegrationByParts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuVariationLayer.
Variable R:realType.
Local Notation RL:=(real_line_metric R).
Local Notation L1:=(@lebesgue_scalar_measure R).
Variable X:topologicalType.
Variable mu:set X->\bar R.
Hypothesis hm:is_measure mu.
Hypothesis hr:is_radon_measure mu.
Variable S:set X.
Hypothesis hS:compact S.
Hypothesis hSnull:mu (~` S)=0.
Variable w:X->R.
Hypothesis hw:continuous (w:X->RL).
Variables a b:R.
Hypothesis hab:a<=b.
Hypothesis hwS:forall x,S x->a<w x<b.

(** Source for [nu_layer_alpha]: Federer 4.2.26, p. 427, "we apply
    2.4.18, 2.6.7 with alpha = L^1 restricted {r: r >= a}".  Definition
    of the measure alpha used here: L^1 restricted to [a,b], which agrees
    with L^1 restricted {r: r >= a} on all subsets of {r: r <= b}. *)
Definition nu_layer_alpha:set R->\bar R:=measure_restrict L1 `[a,b].

(** Source for [nu_layer_profile]: Federer 4.2.26, p. 427, "Letting
    g_i(r) = M(R_i restricted E_r)", with M(R_i restricted E_r) =
    ||R_i||{x: u(x) <= r}.  Definition: the profile g(r) = mu{x: w(x) <=
    r} of the measure mu. *)
Definition nu_layer_profile (r:R):R:=fine (mu [set x|w x<=r]).

(** Source for [nu_layer_total_finite]: Federer 4.2.26, p. 427, the
    finiteness ||R_i||(U) = M(R_i) < oo used in "b g_i(b)".  Supporting
    lemma: a Radon measure carried by a compact set is finite. *)
Lemma nu_layer_total_finite:(mu setT< +oo)%E.
Proof.
have ->:mu setT=mu S.
  apply:(measure_null_modification_value hm hSnull)=>x hx.
  by split=>// _; apply:contrapT.
exact:radon_compact_finite hr S hS.
Qed.

(** Source for [nu_layer_alpha_measure]: Federer 4.2.26, p. 427, alpha
    is a measure (2.1.2).  Supporting lemma. *)
Lemma nu_layer_alpha_measure:is_measure nu_layer_alpha.
Proof.
rewrite /nu_layer_alpha.
exact:(@measure_restrict_is_measure R R L1 (lebesgue_scalar_is_measure R)).
Qed.

(** Source for [nu_layer_alpha_total]: Federer 4.2.26, p. 427, alpha
    has total measure b - a.  Supporting lemma. *)
Lemma nu_layer_alpha_total:nu_layer_alpha setT=(b-a)%:E.
Proof.
by rewrite /nu_layer_alpha /measure_restrict setIT lebesgue_scalar_segment.
Qed.

(** Source for [nu_layer_alpha_radon]: Federer 4.2.26, p. 427, 2.6.7
    requires alpha to be a Radon measure over R.  Supporting lemma. *)
Lemma nu_layer_alpha_radon:@is_radon_measure R RL nu_layer_alpha.
Proof.
have hA:=nu_layer_alpha_measure.
have hfin:(nu_layer_alpha setT< +oo)%E by rewrite nu_layer_alpha_total ltry.
have hle A:(nu_layer_alpha A<=nu_layer_alpha setT)%E.
  exact:measure_mono hA _ _ (@subsetT _ A).
apply:(@countable_locally_finite_metric_radon R RL nu_layer_alpha
  (fun k=>`[-(k%:R),k%:R]) (fun=>setT) hA).
- apply:(@borel_regular_restrict_borel R RL L1 (lebesgue_scalar_is_measure R)
    (lebesgue_scalar_borel_regular R)).
  apply:closed_borel_set; exact:interval_closed.
- exact:locally_compactR.
- by move=>K _; exact:le_lt_trans (hle K) hfin.
- by move=>k; exact:segment_compact.
- move=>x _; exists (Num.bound `|x|)=>//=.
  have hx:=archi_boundP (normr_ge0 x).
  rewrite /= in_itv /= -ler_norml; exact:ltW.
- by move=>k; split=>//; exact:openT.
- by move=>x _; exists 0%N.
Qed.

Local Notation beta:=(measure_pushforward w mu).

(** Source for [nu_layer_beta_radon]: Federer 4.2.26, p. 427, "beta =
    u_# ||R_i||" is a Radon measure over R, as 2.6.7 requires.
    Supporting lemma (2.2.17 for a measure carried by a compact set). *)
Lemma nu_layer_beta_radon:@is_radon_measure R RL beta.
Proof.
have hY:hausdorff_space RL by exact:metric_hausdorff.
have hL:locally_compact (@setT RL) by exact:locally_compactR.
have:=@carried_proper_radon_pushforward R X RL mu hm hr S hSnull w hw hY hL.
apply.
apply:compact_source_continuous_map_proper=>//.
- exact:set_type_compact_whole.
- move=>x.
  exact (@continuous_comp _ X RL (fun z=>(set_val z:X)) w x
    (@set_type_val_continuous X S x) (@hw (set_val x))).
Qed.

(** Source for [nu_layer_beta_carried]: Federer 4.2.26, p. 427, beta is
    carried by the open interval (a,b) since a < inf u(K) <= sup u(K) < b.
    Supporting lemma. *)
Lemma nu_layer_beta_carried (P:set R):
  (forall r,a<r<b->P r)->beta (~` P)=0.
Proof.
move=>hP; apply:le_anti; apply/andP; split; last first.
  exact:measure_nonnegative (measure_pushforward_is_measure w hm) _.
rewrite -hSnull /measure_pushforward; apply:(measure_mono hm)=>x hx hSx.
by apply:hx; apply:hP; exact:hwS.
Qed.

(** Source for [nu_layer_profile_cumulative]: Federer 4.2.26, p. 427,
    2.6.7 is applied with alpha{t: t < r} = r - a and beta{t: t <= r} =
    g(r) for a <= r <= b.  Supporting lemma. *)
Lemma nu_layer_profile_cumulative:
  is_cumulative_function_pair nu_layer_alpha beta a b (fun r=>r-a)
    nu_layer_profile.
Proof.
constructor=>r har hrb.
- rewrite /nu_layer_alpha /measure_restrict.
  rewrite -(lebesgue_scalar_segment har).
  apply:(measure_null_modification_value (lebesgue_scalar_is_measure R)
    (lebesgue_scalar_singleton r))=>t ht.
  rewrite /= !in_itv /=; split.
  + by move=>[/andP [hat htb] htr]; rewrite hat ltW.
  + move=>/andP [hat htr]; split; first by rewrite hat (le_trans htr).
    by rewrite lt_neqAle htr andbT; apply/eqP=>htr'; apply:ht.
- rewrite /nu_layer_profile /measure_pushforward /preimage /=.
  rewrite fineK // ge0_fin_numE ?measure_nonnegative //.
  apply:le_lt_trans nu_layer_total_finite.
  exact:measure_mono hm _ _ (@subsetT _ _).
Qed.

(** Source for [nu_layer_formula]: Federer 4.2.26, p. 427, "Then we
    apply 2.4.18, 2.6.7 with alpha = L^1 restricted {r: r >= a} and beta
    = u_# ||R_i||, and 2.4.9, to conclude
      int u d||R_i|| = int r d(u_# ||R_i||) r = b g_i(b) - int_a^b g_i
      dL^1".
    Direct formalisation of this identity for a Radon measure mu carried
    by a compact set S with a < w < b on S, w continuous; g(b) =
    mu(X) and the integral over [a,b) is with respect to alpha = L^1
    restricted [a,b] (see the header). *)
Theorem nu_layer_formula (c:R):
  is_measure_integral mu (real_total_integrand w) c%:E->
  exists J:R,is_measure_integral nu_layer_alpha
      (real_total_integrand (left_half_open_integrand a b nu_layer_profile))
      J%:E/\nu_layer_profile b=fine (mu setT)/\c=b*nu_layer_profile b-J.
Proof.
move=>hc.
have hbm:=measure_pushforward_is_measure w hm.
have hbr:=radon_borel_regular hm hr.
have [I [J [hI [hJ hIJ]]]]:=radon_cumulative_integration_by_parts
  nu_layer_alpha_measure hbm nu_layer_alpha_radon nu_layer_beta_radon hab
  nu_layer_profile_cumulative.
have hgb:nu_layer_profile b=fine (mu setT).
  rewrite /nu_layer_profile; congr fine.
  apply:(measure_null_modification_value hm hSnull)=>x hx.
  have hSx:S x by apply:contrapT.
  by split=>// _; rewrite /=; have /andP [_ /ltW]:=hwS hSx.
exists J; split=>//; split=>//.
have hgraph x y:partial_function_graph (real_total_integrand w) x y<->
    partial_function_graph (partial_function_precompose w
      (real_total_integrand (fun r:R=>r))) x y.
  have ->:partial_function_graph (partial_function_precompose w
      (real_total_integrand (fun r:R=>r))) x y=
    partial_function_graph (real_total_integrand (fun r:R=>r)) (w x) y.
    by [].
  by rewrite !real_total_integrand_graph.
have hmeas:=measurable_function_graph_equivalent hgraph
  (continuous_real_integrand_measurable hm hbr hw).
have hc':=measure_integral_graph_equivalent hgraph hc.
have hcb:=(measure_pushforward_integral_iff hm hmeas c%:E).1 hc'.
have hone:is_measure_integral beta (real_total_integrand (fun=>1:R))
    (beta setT).
  apply:(measure_characteristic_integral hbm).
  - by constructor=>// x [].
  - exact:measure_measurable_whole hbm.
have hfin:beta setT=(fine (mu setT))%:E.
  rewrite fineK // ge0_fin_numE ?measure_nonnegative //.
  exact:nu_layer_total_finite.
rewrite hfin in hone.
have hsub:=real_total_integral_subtract hbm hcb
  (real_total_integral_scale hbm a hone).
have hI':is_measure_integral beta
    (real_total_integrand (right_half_open_integrand a b (fun r=>r-a)))
    (c-a*fine (mu setT))%:E.
  apply:(summable_total_almost_equal_integral hbm) hsub _.
  apply:nu_layer_beta_carried=>r /andP [har hrb] /=.
  rewrite /right_half_open_integrand.
  have ->:(a<r)&&(r<=b) by rewrite har ltW.
  by rewrite mulr1.
have hIe:=measure_integral_unique hI hI'.
move:hIe=>[->] in hIJ.
rewrite hgb in hIJ *.
have hfa:(a-a)*nu_layer_profile a=0 by rewrite subrr mul0r.
rewrite hfa subr0 in hIJ.
have ->:c=(c-a*fine (mu setT)+J)+a*fine (mu setT)-J by ring.
by rewrite hIJ; ring.
Qed.

End NuVariationLayer.
