(** MK2, Lemma 6.11, p. 18. The initial Laplace operator
    is bounded by the second derivative part of the Sobolev norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanLebesgueHaar GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormInequalities InnerNormTopologyAdapters InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP FiniteCoordinates EuclideanRankOneInner SphereIntegralParametric Hom EllipticSystemForms EllipticSymbolOperator
  SubspaceCarrier MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP RegularityHomColumns.
From GT2001 Require Import SobolevGradientLength.
From MK2 Require Import Ellipticity WeakEllipticFlux WeakFluxDivergence.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace DirichletJetNorms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletLaplaceForwardBound.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (e i) (ey j)).
Local Notation J2 := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W0 := (@mk2_6_11_sobolev_hessian R m k).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp hMass hVol).
Local Notation v z := (@subspace_val R V S (repr z)).
Local Notation K := (@mk2_6_11_sobolev_space R m k U hU p mass hp hMass hVol).
Local Notation lc f hf := (@mk2_6_11_load_class R E k mu p hm (ltW hp) f hf).
Local Notation P := (@mk2_6_11_load_coordinates R E k mu p).
Local Notation NQ := (@mk2_6_11_load_norm R E k mu p hm (ltW hp)).
Local Notation Z2 := (@mk2_6_11_hessian_coordinate_norm R m k U hU p mass hp hMass hVol).
Local Notation c := (@elliptic_coefficient R m k b0).
Local Notation f0 z := (@mk2_6_11_weak_flux_density R m k
  (@mk2_6_11_weak_flux_partial R m k (fun _ => b0) (G (v z)) (W0 (v z)) (fun _ _ _ _ _ => 0))).

Local Notation cdim := ((m * m * k)%:R : R).
Theorem mk2_6_11_laplace_load_forward_bound (z : K) (h0 : P (f0 z)) :
  NQ (lc (f0 z) h0) <= (k%:R * cdim) * Z2 z.
Proof.
rewrite mk2_6_11_load_normE.
pose w x := \sum_(j : J2) `|v z (inr (inr j)) x|.
have [_ [hw [_ hwN]]] := @mk2_6_11_sobolev_coordinate_majorants R m k U hU p mass hp hMass hVol z.
have hw0 x : 0 <= w x by apply: sumr_ge0=> i _; exact: normr_ge0.
have hC i j a b : `|c i j a b| <= 1.
  rewrite /elliptic_coefficient mk2_6_5_laplacian_form_value.
  have h := @inner_cauchy R H (@euclidean_hom_inner_product R m k) hH (r1 i j) (r1 a b).
  by rewrite !rank_one_norm !coordinate_basis_inner_norm !mul1r in h.
have hTerm i l j x : `|W0 (v z) i l j x| <= w x.
  rewrite /W0 /w (bigD1 (i,l,j)) //= lerDl.
  by apply: sumr_ge0=> r _; exact: normr_ge0.
have hF j x : `|f0 z x j| <= cdim * w x.
  have e0 : f0 z x j = \sum_(i < m) \sum_(l < m) \sum_(b < k) c i j l b * W0 (v z) i l b x.
    rewrite /mk2_6_11_weak_flux_density ffunE /mk2_6_11_weak_flux_partial.
    apply: eq_bigr=> i _; apply: eq_bigr=> l _; apply: eq_bigr=> b _.
    change (c i j l b * W0 (v z) i l b x+(0 : Hom X R^o) (e i)*G (v z) x (e l) b = c i j l b * W0 (v z) i l b x).
    by rewrite hom_zeroE mul0r addr0.
  rewrite e0.
  have eSum : (\sum_(i < m) \sum_(l < m) \sum_(b < k) w x)=cdim*w x.
    by rewrite !sumr_const !card_ord !mulr_natl !mulrnA (mulrnAC (w x) k m) (mulrnAC (w x *+ m) k m).
  rewrite -eSum.
  apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> i _.
  apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> l _.
  apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> b _.
  rewrite normrM.
  apply: le_trans _ (hTerm i l b x).
  have h := @ler_wpM2r R `|W0 (v z) i l b x| (normr_ge0 _) _ _ (hC i j l b).
  by rewrite mul1r in h.
have hLen := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp) _ h0.
pose C := k%:R * cdim.
have hC0 : 0 <= C by rewrite /C mulr_ge0 ?ler0n.
have hKw := @total_scalar_lp_scale R E mu hm p%:E C _ hw.
apply: le_trans _ (ler_wpM2l hC0 hwN).
have hScale := @function_seminorm_scale R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) C w hw.
rewrite (ger0_norm hC0) in hScale.
rewrite -hScale.
apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ hLen hKw)=> x.
rewrite !ger0_norm ?inner_norm_nonnegative ?mulr_ge0 ?hw0 //.
have h := @euclidean_norm_coordinate_sum R k (f0 z x).
rewrite inner_norm_topologyE in h.
apply: le_trans h _.
have eSum : (\sum_(j < k) cdim*w x)=C*w x.
  rewrite sumr_const card_ord /C (mulr_natl cdim k).
  exact: esym (mulrnAl cdim (w x) k).
rewrite -eSum.
by apply: ler_sum=> j _; exact: hF j x.
Qed.
End DirichletLaplaceForwardBound.
