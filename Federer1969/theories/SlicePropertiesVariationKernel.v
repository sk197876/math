(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion: the passage
    from sets to bounded functions ("then in general through linearity
    and approximation").

    Abstract measure theory (Federer 2.4.2-2.4.4, pp. 81-82): lam is a
    measure on Y, m(y) (= ||<T,f,y>||) for y in Y and sigma (= ||T
    restricted f^# Omega||) are finite measures on Z.  A real function
    g on Z satisfies [slice_kernel_inv] if g is m(y) integrable for
    every y, sigma integrable, and y |-> integral g dm(y) is lam
    integrable with integral = integral g dsigma.  The class is linear
    (slice_kernel_inv_linear) and contains the characteristic
    functions of the sets A for which integral m(y)(A) dlam y =
    sigma(A) (slice_kernel_inv_indicator).  If Psi is the uniform limit
    of functions G_j in the class, with 0 <= Psi - G_j <= s_j and
    s_j (j + 1) <= c, then Psi is in the class (slice_kernel_limit).
    The integrability of a uniform limit is proved by the squeeze of
    upper and lower integrals (slice_sandwich_integral) and
    measure_bounds_equal_measurable
    (SlicePropertiesVariationLimit.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  ExtendedRealPartial PartialFunctionUP PartialFunctionBasic
  PartialExtendedArithmetic PartialExtendedOrderLoci MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralBoundsOrder MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureUpperIntegralMonotone
  SummableRealFunctionUP SummableRealArithmetic CharacteristicFunctionUP
  MeasureCharacteristicIntegral MeasureIntegralGraphEquivalence
  SlicePropertiesBoundsMeasurability SlicePropertiesRestrictionFunction
  MeasureSplit SlicePropertiesVariationLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Local Notation rt g:=(real_total_integrand g).

(** Source for [slice_kernel_inv]: the class of bounded functions g on
    U with "integral ||<T,f,y>|| (g) dL^n y = ||T restricted f^#
    Omega|| (g)", Federer 4.3.2 (2), p. 439, in abstract form (lam =
    L^n, m(y) = ||<T,f,y>||, sigma = ||T restricted f^# Omega||), with
    the integrals of 2.4.2, p. 81.  Definition. *)
Definition slice_kernel_inv (R:realType) (Y Z:choiceType)
    (lam:set Y->\bar R) (m:Y->set Z->\bar R) (sigma:set Z->\bar R)
    (g:Z->R) : Prop :=
  exists (F:Y->R) (b:R),
    (forall y,is_measure_integral (m y) (rt g) (F y)%:E) /\
    is_measure_integral sigma (rt g) b%:E /\
    is_measure_integral lam (rt F) b%:E.

Section SliceKernel.
Variables (R:realType) (Y Z:choiceType) (lam:set Y->\bar R).
Variables (m:Y->set Z->\bar R) (sigma:set Z->\bar R).
Hypothesis hlam:is_measure lam.
Hypothesis hmm:forall y,is_measure (m y).
Hypothesis hsm:is_measure sigma.
Local Notation inv g:=(slice_kernel_inv lam m sigma g).

(** Source for [slice_kernel_inv_linear]: "linearity", Federer 4.3.2
    (2), p. 439, by the linearity of the integrals, 2.4.4, p. 82.
    Supporting lemma. *)
Lemma slice_kernel_inv_linear (d:R) (g1 g2:Z->R):
  inv g1->inv g2->inv (fun z=>d*g1 z+g2 z).
Proof.
move=>[F1 [b1 [h1y [h1s h1l]]]] [F2 [b2 [h2y [h2s h2l]]]].
exists (fun y=>d*F1 y+F2 y),(d*b1+b2);split;[move=>y|split].
- exact:(real_total_integral_add (hmm y)
    (real_total_integral_scale (hmm y) d (h1y y)) (h2y y)).
- exact:(real_total_integral_add hsm (real_total_integral_scale hsm d h1s)
    h2s).
- exact:(real_total_integral_add hlam (real_total_integral_scale hlam d h1l)
    h2l).
Qed.

(** Source for [slice_kernel_set_integral]: integral m(y)(A) dlam y =
    sigma(A) with finite values, restated with real integrands,
    Federer 2.4.2, p. 81, as used in 4.3.2 (2), p. 439.  Supporting
    lemma. *)
Lemma slice_kernel_set_integral (A:set Z):
  (forall y,(m y A< +oo)%E)->(sigma A< +oo)%E->
  is_measure_integral lam (partial_function_total (fun y=>m y A))
    (sigma A)->
  is_measure_integral lam (rt (fun y=>fine (m y A))) (fine (sigma A))%:E.
Proof.
move=>hfA hsA hset.
have hf y:m y A \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative (hmm y)).
have hs:sigma A \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative hsm).
rewrite (fineK hs).
apply:(measure_integral_graph_equivalent _ hset)=>y v;split=>hv.
  by apply/real_total_integrand_graph;rewrite (fineK (hf y));exact:hv.
by move/real_total_integrand_graph:hv;rewrite (fineK (hf y))=>hv;exact:hv.
Qed.

(** Source for [slice_kernel_inv_indicator]: the characteristic
    function of a set A with integral m(y)(A) dlam y = sigma(A)
    belongs to the class, Federer 2.4.4, p. 82, as used in 4.3.2 (2),
    p. 439.  Supporting lemma. *)
Lemma slice_kernel_inv_indicator (A:set Z) (chi:Z->R):
  is_characteristic_function A chi->
  (forall y,measure_measurable (m y) A)->measure_measurable sigma A->
  (forall y,(m y A< +oo)%E)->(sigma A< +oo)%E->
  is_measure_integral lam (partial_function_total (fun y=>m y A))
    (sigma A)->inv chi.
Proof.
move=>hc hAm hAs hfA hsA hset.
have hf y:m y A \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative (hmm y)).
have hs:sigma A \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative hsm).
exists (fun y=>fine (m y A)),(fine (sigma A));split;[move=>y|split].
- rewrite (fineK (hf y)).
  exact:(measure_characteristic_integral (hmm y) hc (hAm y)).
- rewrite (fineK hs).
  exact:(measure_characteristic_integral hsm hc hAs).
- exact:slice_kernel_set_integral.
Qed.

Hypothesis hmfin:forall y,(m y setT< +oo)%E.
Hypothesis hsfin:(sigma setT< +oo)%E.
Hypothesis hK:is_measure_integral lam (rt (fun y=>fine (m y setT)))
  (fine (sigma setT))%:E.
Variables (Psi:Z->R) (G:nat->Z->R) (s:nat->R) (c:R).
Hypothesis hG:forall j z,0<=Psi z-G j z<=s j.
Hypothesis hs:forall j,0<=s j /\ s j*(j.+1)%:R<=c.
Hypothesis hinv:forall j,inv (G j).

(** Source for [slice_kernel_single]: a uniform limit Psi of
    functions G_j integrable for a finite measure nu, 0 <= Psi - G_j <=
    s_j, is nu integrable and integral G_j dnu <= integral Psi dnu <=
    integral G_j dnu + s_j nu(Z), Federer 2.4.2-2.4.4, pp. 81-82, as
    used in 4.3.2 (2), p. 439 ("approximation").  Supporting lemma. *)
Lemma slice_kernel_single (nu:set Z->\bar R):is_measure nu->
  (nu setT< +oo)%E->
  (forall j,exists a:R,is_measure_integral nu (rt (G j)) a%:E)->
  measure_upper_integral nu (rt Psi) \is a fin_num /\
  is_measure_integral nu (rt Psi) (measure_upper_integral nu (rt Psi)) /\
  forall j (a:R),is_measure_integral nu (rt (G j)) a%:E->
    a<=fine (measure_upper_integral nu (rt Psi))<=a+s j*fine (nu setT).
Proof.
move=>hnu hnf hj.
have h1:=slice_rt_one hnu hnf.
have ht:0<=fine (nu setT) by apply:fine_ge0;exact:measure_nonnegative.
have hup j a:is_measure_integral nu (rt (G j)) a%:E->
    is_measure_integral nu (rt (fun z=>G j z+s j*1))
      (a+s j*fine (nu setT))%:E.
  move=>hI;exact:(real_total_integral_add hnu hI
    (real_total_integral_scale hnu (s j) h1)).
have hle j z:G j z<=Psi z<=G j z+s j*1.
  by have/andP[h0 h1']:=hG j z;rewrite mulr1;apply/andP;split;lra.
have hsand:forall j:nat,exists (g h:Z->R) (a e:R),
    (forall z,g z<=Psi z<=h z) /\ is_measure_integral nu (rt g) a%:E /\
    is_measure_integral nu (rt h) (a+e)%:E /\
    e*(j.+1)%:R<=c*fine (nu setT).
  move=>j;have[a hIa]:=hj j;have[_ hs1]:=hs j.
  exists (G j),(fun z=>G j z+s j*1),a,(s j*fine (nu setT)).
  split;first exact:hle.
  split;first exact:hIa.
  split;first exact:hup.
  by rewrite mulrAC;exact:ler_wpM2r.
have[hfin hI]:=slice_sandwich_integral hnu hsand.
split=>//;split=>// j a hIa.
have hIf:is_measure_integral nu (rt Psi)
    (fine (measure_upper_integral nu (rt Psi)))%:E by rewrite fineK.
apply/andP;split.
  apply:(slice_rt_integral_mono hnu hIa hIf)=>z.
  by have/andP[hz _]:=hle j z.
apply:(slice_rt_integral_mono hnu hIf (hup j a hIa))=>z.
by have/andP[_ hz]:=hle j z.
Qed.

(** Source for [slice_kernel_limit]: "then in general through
    linearity and approximation", Federer 4.3.2 (2), p. 439: the class
    [slice_kernel_inv] is closed under uniform limits Psi of
    sequences G_j with 0 <= Psi - G_j <= s_j, s_j (j + 1) <= c; the
    integrals are the upper integrals.  Supporting theorem. *)
Theorem slice_kernel_limit:
  (forall y,measure_upper_integral (m y) (rt Psi) \is a fin_num /\
    is_measure_integral (m y) (rt Psi) (measure_upper_integral (m y) (rt Psi)))
  /\ measure_upper_integral sigma (rt Psi) \is a fin_num /\
  is_measure_integral sigma (rt Psi) (measure_upper_integral sigma (rt Psi))
  /\ is_measure_integral lam
    (rt (fun y=>fine (measure_upper_integral (m y) (rt Psi))))
    (measure_upper_integral sigma (rt Psi)).
Proof.
have hmj y j:exists a:R,is_measure_integral (m y) (rt (G j)) a%:E.
  by have[F [b [hF _]]]:=hinv j;exists (F y).
have hsj j:exists a:R,is_measure_integral sigma (rt (G j)) a%:E.
  by have[F [b [_ [hb _]]]]:=hinv j;exists b.
have hY y:=slice_kernel_single (hmm y) (hmfin y) (hmj y).
have[hfx [hIx hbx]]:=slice_kernel_single hsm hsfin hsj.
pose J:=fun y=>fine (measure_upper_integral (m y) (rt Psi)).
pose x:=fine (measure_upper_integral sigma (rt Psi)).
have hkt:0<=fine (sigma setT) by apply:fine_ge0;exact:measure_nonnegative.
have hJ j:exists (F:Y->R) (b:R),is_measure_integral lam (rt F) b%:E /\
    (forall y,F y<=J y<=F y+s j*fine (m y setT)) /\
    b<=x<=b+s j*fine (sigma setT).
  have[F [b [hF [hb hl]]]]:=hinv j.
  exists F,b;split=>//;split;last exact:(hbx j b hb).
  by move=>y;have[_ [_ hB]]:=hY y;exact:(hB j (F y) (hF y)).
have hsand:forall j:nat,exists (g h:Y->R) (a e:R),
    (forall y,g y<=J y<=h y) /\ is_measure_integral lam (rt g) a%:E /\
    is_measure_integral lam (rt h) (a+e)%:E /\
    e*(j.+1)%:R<=c*fine (sigma setT).
  move=>j;have[F [b [hl [hFJ _]]]]:=hJ j;have[_ hs1]:=hs j.
  exists F,(fun y=>F y+s j*fine (m y setT)),b,(s j*fine (sigma setT)).
  split;first exact:hFJ.
  split;first exact:hl.
  split;first exact:(real_total_integral_add hlam hl
    (real_total_integral_scale hlam (s j) hK)).
  by rewrite mulrAC;exact:ler_wpM2r.
have[hfL hIL]:=slice_sandwich_integral hlam hsand.
pose L:=fine (measure_upper_integral lam (rt J)).
have hILf:is_measure_integral lam (rt J) L%:E by rewrite /L fineK.
have hLx j:`|L-x|*(j.+1)%:R<=c*fine (sigma setT).
  have[F [b [hl [hFJ hbx']]]]:=hJ j;have[hs0 hs1]:=hs j.
  have hL1:b<=L.
    apply:(slice_rt_integral_mono hlam hl hILf)=>y.
    by have/andP[hy _]:=hFJ y.
  have hL2:L<=b+s j*fine (sigma setT).
    apply:(slice_rt_integral_mono hlam hILf (real_total_integral_add hlam hl
      (real_total_integral_scale hlam (s j) hK)))=>y.
    by have/andP[_ hy]:=hFJ y.
  have hd:`|L-x|<=s j*fine (sigma setT).
    by move/andP:hbx'=>[h1 h2];rewrite ler_norml;apply/andP;split;lra.
  apply:(le_trans (ler_wpM2r (ler0n _ _) hd)).
  by rewrite mulrAC;exact:ler_wpM2r.
have hc:0<=c by have[h0 h1]:=hs 0%N;apply:(le_trans _ h1);
  apply:mulr_ge0=>//;exact:ler0n.
have hLeq:L=x.
  apply/eqP;rewrite -subr_eq0;apply/eqP.
  exact:(slice_real_null (mulr_ge0 hc hkt) hLx).
split;first by move=>y;have[hf [hI _]]:=hY y.
split=>//;split=>//.
rewrite -(fineK hfx) -/x -hLeq;exact:hILf.
Qed.

End SliceKernel.
