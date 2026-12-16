(** OpenAI (2026), Lemma 8.1. The two mass estimates over the cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import RadialKernel RadialWeights MeanCutoff
  InwardCollarDepth InwardCutoffProfile InwardWeightEstimate InwardSignedWeight
  InwardProduct InwardMesh InwardCover InwardTent.

From Federer Require Import HilbertFormCompactness NormCoordinateSystemUP
  RealMetricBackground CoveringFamilyUP.
From OpenAI2026aer Require Import BaseDistance InwardChartRadius InwardContinuous
  ChartPullback InwardCellWeights.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP MeasureRestriction MeasurePushforward MeasureSubsetIntegral
  TopologicalBorel MeasureAlmostUP CompactSupportFunctionUP.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation
  InwardDual InwardMassSum InwardChartMass InwardLocalTest InwardChartFamily.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardFamilyMass.
Variables (R : realType) (m n : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation depth := (@aer_inward_depth R).
Variables (r h L : R).
Variables (p : nat) (M : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h L).
Local Notation K := ((4*(L+1))^+m).
Local Notation A := (4+8*K).
Local Notation G := ((p%:R:R)+2*M).
Local Notation D x := (depth r (N x^+2)).
Local Notation w x := (aer_phi p r (N x^+2)).
Variables (k : nat) (z : 'I_k -> X) (f df : R -> R).
Local Notation theta := (@aer_inward_piece R X l k z).
Local Notation bulk := (fun x : X => aer_inward_bulk p r h f (N x^+2)).
Local Notation hit := (fun i x => aer_inward_hit (L* l) (z i) x).
Local Notation J i := (2^+p*w (z i)).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1) (large : 1 <= L)
  (profile : aer_inward_profile f df M)
  (cover : aer_inward_cover r t l L z).
Local Notation cut := (aer_inward_profile_cut profile).
Local Notation centres := (aer_inward_cover_range cover).
Local Notation mesh := (@aer_inward_mesh_size R r h L rp hp small large).
Local Notation cmp := (@aer_inward_cell_weight R m r h L rp hp small large p).
Local Notation room := (@aer_inward_enlargement R m r h L rp hp small large).
Local Notation inn i x := (mdist (z i) x < l).
Local Notation hA := (@euclidean_inner_productP R n).
Local Notation Y := (inner_metric_space hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GV := (inner_norm_real_norm hA).
Variables (S W : set Y) (A0 Q0 : set X) (phi : Y -> X) (psi : X -> Y).
Hypothesis chart : is_norm_coordinate_system GV GN S W A0 phi psi 2%N.
Variables (U : set Y) (s rho : Y -> R) (u : Y -> Y).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A0 psi rho)
  (far : forall y, S y -> ~ W y -> r^+2 <= s y)
  (in0 : forall x, N x < r -> Q0 x)
  (qa : Q0 `<=` A0)
  (pp : (0 < p)%N) (wide : 20 <= L).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).
Local Notation cell i := (ob (z i) (4*(5* l))).
Local Notation big0 i := (cb (z i) (4*(5* l))).
Local Notation patch := (psi @` Q0).
Local Notation back := (aer_chart_lift phi psi Q0).
Local Notation chi := (@CharacteristicFunction.value R Y).
Local Notation law := (@CharacteristicFunction.laws R Y).
Local Notation C := (@aer_inward_weight_constant R m L p M).
Local Notation v := (@aer_inward_cell_test R m r h L p M k z f).
Local Notation signed := (@aer_inward_cell_signed R m r h L p M k z f df
  rp hp small large profile cover).
Local Notation part := (@aer_inward_weight_unity R m r h L p M k z f df
  rp hp small large profile cover).
Local Notation poly y := (aer_phi p r (s y)).
Local Notation bulk0 y := (aer_inward_bulk p r h f (s y)).
Local Notation q0 i := (w (z i)).
Variables (nu mu : set Y -> \bar R).
Hypotheses (cq : compact Q0) (mn : is_measure nu) (mm : is_measure mu)
  (bn : forall Z, borel_set Z -> measure_measurable nu Z)
  (bm : forall Z, borel_set Z -> measure_measurable mu Z)
  (fn : (nu patch < +oo)%E) (fm : (mu patch < +oo)%E)
  (ae : measure_almost_everywhere nu S).
Local Notation coord m0 := (measure_pushforward phi (measure_restrict m0 patch)).
Hypotheses (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
  (ma : is_measure (coord mu)) (mr : is_radon_measure (coord mu)).
Variable q : R.
Local Notation Y0 := (aer_mass_action na nr ma mr q).
Local Notation mass := (aer_mass_excess S nu mu q).
Local Notation test := (@aer_inward_continuous R Y S s r).
Local Notation dual := (@aer_inward_bulk_bound R Y S s r nu mu q).
Local Notation int m0 g b := (is_measure_integral m0 (real_total_integrand g) b%:E).
Local Notation ref g b := (is_measure_subset_integral mu S (real_total_integrand g) b%:E).
Local Notation part0 := (@aer_inward_family_unity R m n r h L p M k z f df
  rp hp small large profile cover S W A0 Q0 phi psi chart U s rho u dist normal far in0 pp).
Local Notation space0 := (@aer_inward_family_room R m n r h L k z
  rp hp small large cover S W A0 Q0 phi psi chart U s rho u dist normal in0 qa wide).
Local Notation part1 := (@aer_inward_family_signed_sum R m n r h L p M k z f df
  rp hp small large profile cover S W A0 Q0 phi psi chart U s rho u dist normal far in0 qa pp).
Variable R0 : set X -> \bar R.
Hypothesis tv : aer_total_variation Y0 R0.
Local Notation room0 i := (ob (z i) (5* l)).


(** Source for [aer_inward_family_action]: blueprint eq:in:localscalar
    and eq:in:bulkvariation. Apply the local variation estimate
    to each product and add the resulting scalar estimates. *)
Theorem aer_inward_family_action (g : Y -> R) (b d : 'I_k -> R) :
  test g ->
  (forall y, S y -> g y <> 0 -> s y <= (r/2)^+2 \/ 0 < bulk0 y) ->
  (forall i, 0 <= b i) ->
  (forall i x, inn i x -> `|g (psi x)| <= b i) ->
  (forall i, (R0 (room0 i) <= (d i)%:E)%E) ->
  exists a, mass g a /\ `|a| <= \sum_i b i*d i.
Proof.
move=> cg active size bound charge.
apply: (@aer_inward_mass_pieces R Y S nu mu mn mm q k (fun i => back (theta i))
  g (fun i => b i*d i) ae).
  by move=> y sy nz; exact (part0 sy (active y sy nz)).
move=> i.
have [/andP[lp _] _ _ _] := mesh.
have [incl close] := space0.2 i.
have large0 : ob (z i) (2* l) `<=` big0 i.
  by move=> x near; apply: (le_trans (ltW near)); lra.
have [tn off _ ct] := @aer_inward_weight_piece R m r h L p M k z f df
  rp hp small large profile cover i.
exact (@aer_inward_local_action R m n S W A0 Q0 phi psi chart cq qa s r (z i) l
  (theta i) g lp (subset_trans large0 incl) (fun x cx => close x (large0 x cx))
  ct tn off cg nu mu mn mm bn bm fn fm na nr ma mr q R0 tv
  (b i) (d i) (charge i) (size i) (bound i)).
Qed.

(** Source for [aer_inward_family_average]: blueprint eq:in:localscalar.
    Use the local variation estimate before identifying the
    selected integer. The coefficient is allowed to grow
    linearly with that integer. *)
Theorem aer_inward_family_average (a F T e b : R) (g : Y -> R) :
  0 <= a -> a*r^+m = 1 -> 0 <= F -> 0 <= T -> 0 <= e -> 0 <= q ->
  test g -> (forall y, S y -> g y <> 0 -> s y <= (r/2)^+2) ->
  (forall y, S y -> `|g y| <= F*a) ->
  (forall i, (R0 (room0 i) <= (T*(1+q)*(e* l^+m))%:E)%E) ->
  int nu g b -> ref g 1 ->
  `|b-q| <= F*T*8^+m*e*(1+q).
Proof.
move=> an one fn0 tn en qn cg active bound charge ig rg.
have [/andP[lp _] _ _ _] := mesh.
have cap i x (in1 : inn i x) : `|g (psi x)| <= F*a.
  have hx : big0 i x by apply: (le_trans (ltW in1)); lra.
  exact (bound _ (norm_coordinate_backward_membership chart
    (@qa _ ((space0.2 i).1 x hx))).1).
have [c [action hi]] := @aer_inward_family_action g (fun _ => F*a)
  (fun _ => T*(1+q)*(e* l^+m)) cg (fun y sy nz => or_introl (active y sy nz))
  (fun _ => mulr_ge0 fn0 an) cap charge.
have sum0 : \sum_(i < k) F*a*(T*(1+q)*(e* l^+m)) = F*a*(T*(1+q)*(e* l^+m))*k%:R.
  by rewrite sumr_const card_ord mulr_natr.
rewrite (aer_inward_mass_average ig rg action) sum0 in hi.
apply: (le_trans hi).
have eqn : F*a*(T*(1+q)*(e* l^+m))*k%:R = F*a*T*(1+q)*e*(k%:R* l^+m) by ring.
have nn := mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 fn0 an) tn) (addr_ge0 ler01 qn)) en.
rewrite eqn; apply: (le_trans (ler_wpM2l nn (aer_inward_cover_total cover))).
have eq0 : F*a*T*(1+q)*e*(8^+m*r^+m) = F*T*8^+m*e*(1+q)*(a*r^+m) by ring.
by rewrite eq0 one mulr1.
Qed.

(** Source for [aer_inward_family_dual]: blueprint eq:in:bulkvariation.
    The enlarged charge is multiplied by the value of the
    radial weight at the corresponding centre. *)
Theorem aer_inward_family_dual (scale T H E0 C0 : R) (d : 'I_k -> R) :
  0 <= scale -> 0 <= T -> 0 <= E0 -> 2^+p*T*H <= C0 ->
  (forall i, (R0 (room0 i) <= (T*d i)%:E)%E) ->
  (\sum_i scale*q0 i*d i) <= H*E0 ->
  dual (fun y => scale*bulk0 y) (C0*E0).
Proof.
move=> sn tn en c0 charge sum g b bn0 cg cap.
have [/andP[lp _] _ _ _] := mesh.
have active y (sy : S y) (nz : g y <> 0) : 0 < bulk0 y.
  have yn := aer_inward_base_nonnegative dist far sy.
  have nn := (andP (@aer_inward_split_bounds R p r h f (aer_mean_range cut) _ yn).2).1.
  rewrite lt_neqAle nn andbT eq_sym; apply/eqP=> eqn; apply: nz.
  by have := cap y sy; rewrite eqn !mulr0 normr_le0=> /eqP.
have bounds i := @aer_inward_weight_cap R m r h L p M k z f df
  rp hp small large profile cover i.
have high i x (dx : inn i x) : `|g (psi x)| <= b*(scale*J i).
  have hx : big0 i x by apply: (le_trans (ltW dx)); lra.
  have ax := @qa _ ((space0.2 i).1 x hx).
  have le := cap _ (norm_coordinate_backward_membership chart ax).1.
  rewrite (aer_inward_chart_square chart dist normal ax) in le.
  exact (le_trans le (ler_wpM2l bn0 (ler_wpM2l sn (andP ((bounds i).2 x dx)).2))).
have [a [value hi]] := @aer_inward_family_action g (fun i => b*(scale*J i))
  (fun i => T*d i) cg (fun y sy nz => or_intror (active y sy nz))
  (fun i => mulr_ge0 bn0 (mulr_ge0 sn (ltW (bounds i).1))) high charge.
exists a; split=> //; apply: (le_trans hi).
have eqn i : b*(scale*J i)*(T*d i) = b*(2^+p*T)*(scale*q0 i*d i) by ring.
under eq_bigr do rewrite eqn.
have nn := mulr_ge0 bn0 (mulr_ge0 (exprn_ge0 p (ler0n R 2)) tn).
rewrite -mulr_sumr; apply: (le_trans (ler_wpM2l nn sum)).
by rewrite -mulrA [2^+p*T*(_*_)]mulrA; exact (ler_wpM2l bn0 (ler_wpM2r en c0)).
Qed.

(** Source for [aer_inward_family_masses]: blueprint eq:in:bulksigned.
    The signed estimate is applied to the normalised tests.
    Linearity restores their original sizes in the final sum. *)
Theorem aer_inward_family_masses (a : R) :
  exists b : 'I_k -> R, (forall i, mass (back (v i)) (b i)) /\
    mass (fun y => a*bulk0 y) (\sum_i a*C*q0 i*b i).
Proof.
have [/andP[lp _] _ _ _] := mesh.
pose b i := Y0 (v i).
have cell0 i : mass (back (v i)) (b i).
  have wt := (signed i).1.
  have [probe _] := aer_inward_signed_compact lp wt.
  have cap x : `|v i x| <= 1 by have [nn hi] := andP (aer_inward_signed_range wt x); rewrite ger0_norm.
  exact (@aer_inward_chart_mass R m n S W A0 Q0 phi psi chart cq qa nu mu
    mn mm bn bm fn fm na nr ma mr q (v i) 1 ler01 probe cap).
exists b; split=> //.
have total := @aer_inward_mass_sum R Y S nu mu mn mm q k
  (fun i y => a*C*q0 i*back (v i) y) (fun i => a*C*q0 i*b i)
  (fun i => aer_inward_mass_scale mn mm (a*C*q0 i) (cell0 i)).
exact (aer_inward_mass_agreement mn ae (fun y sy => part1 a sy) total).
Qed.
End InwardFamilyMass.
