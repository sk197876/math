(** Federer (1969), 4.1.7, p. 359, and 4.1.8, p. 361.
    A smooth image preserves the total of a compact
    degree-zero current. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormOpenDomainLaws NormOpenPreimage InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms AlternatingZero AlternatingDual
  CurrentSpaces CurrentZeroCovectorMaps CurrentSupportGeometry
  CurrentScalarCutoffs CurrentCompactSmoothValue CurrentCompactSmoothAgreement
  CurrentProperSupport CurrentPushforwardUP CurrentPushforwardExistence CurrentPushforwardSealed
  CurrentPushforwardDirac CurrentPushforwardSupport CurrentPushforwardNormality
  SmoothCompactSet SmoothCompactImage SmoothTestSpaces SmoothFormPullbackUP SmoothFormPullbackSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCompactZeroPushforwardTotal.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables i j : nat.
Local Notation X v := (R_n R v).
Local Notation N v := (inner_norm (@euclidean_inner_productP R v)).
Local Notation hN v := (inner_norm_real_norm (@euclidean_inner_productP R v)).
Local Notation M v := (real_norm_metric_space (hN v)).
Local Notation U v := (@setT (X v)).
Local Notation hU v := (fun x : X v => fun _ : True => @norm_full_domain_interior R (X v) (N v) x).
Local Notation C v := (@current_space R h2 v (U v) (hU v) 0%N).
Local Notation spt v := (@current_support R h2 v (U v) (hU v) 0%N).
Local Notation DT v := (@current_test_space R h2 v (U v) (hU v) 0%N).
Local Notation tv v := (@current_test_value R h2 v (U v) (hU v) 0%N).
Local Notation inc v := (smooth_test_inclusion (@current_smooth_space_laws R h2 v (U v) (hU v) 0%N)).
Local Notation E v := (@current_smooth_space R h2 v (U v) (hU v) 0%N).
Local Notation sv v := (@current_smooth_value R h2 v (U v) (hU v) 0%N).
Local Notation zf v := (@zero_form R (X v) R^o).
Local Notation coef v := (@current_zero_form_coefficient R v).
Local Notation total v T hT := (@current_compact_total R h2 v (U v) (hU v) T hT).
Variable f : X i -> X j.
Local Notation range := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Hypothesis hf : norm_class_all_orders (hN i) (hN j) (U i) f.
Local Notation Pull := (@SmoothFormPullback.operator R h2 i j 0%N
  (U i) (U j) (hU i) (hU j) f range hf).
Local Notation Proper T := (@is_current_proper_on_support R h2 i j 0%N (U i) (hU i) (U j) T f range).
Local Notation Push T hp := (@CurrentPushforward.value R h2 i j 0%N
  (U i) (U j) (hU i) (hU j) T f range hf hp).

(** Source for [current_whole_smooth_scalar_pullback_value]:
    the degree-zero pullback \(\chi\circ f\) used by Federer
    4.3.20, p. 463, is the original pullback of 4.1.7,
    p. 359, in degree zero. *)
Lemma current_whole_smooth_scalar_pullback_value (chi : E j) x :
  sv i (Pull chi) x = zf i (coef j (sv j chi (f x))).
Proof.
have [_ [L [_ hValue]]] := (@SmoothFormPullback.laws R h2 i j 0%N
  (U i) (U j) (hU i) (hU j) f range hf) chi x Logic.I.
rewrite hValue -[A_m_dual (hom_as_linear L) (sv j chi (f x))]current_zero_form_coefficient_inverse.
congr (zf i _).
exact: (@current_pullback_zero_coefficient R (X i) (X j) L (sv j chi (f x))).
Qed.

(** Source for [current_compact_zero_pushforward_total]:
    the total under smooth projection in Federer 4.1.8,
    p. 361, and the smooth image formula of 4.1.7, p. 359.
    Choose a target cutoff equal to one near the entire
    image of the source support, then pull it back. *)
Theorem current_compact_zero_pushforward_total (T : C i) (hp : Proper T)
    (hT : @compact (M i) (spt i T)) (hQ : @compact (M j) (spt j (Push T hp))) :
  total j (Push T hp) hQ = total i T hT.
Proof.
pose K := @Build_smooth_compact_set R (X i) (N i) (hN i) (U i) (spt i T)
  (fun _ _=>Logic.I) hT.
pose L := @smooth_compact_image R (X i) (X j) (N i) (N j) (hN i) (hN j)
  (U i) (U j) f range (norm_class_continuous (hf 0%N)) K.
have [beta [W [hW [hLW [hWU hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 j (U j) (hU j) L.
have hQW : spt j (Push T hp) `<=` W.
  move=> x hx; apply: hLW.
  exact: (@current_pushforward_support_image R h2 i j 0%N (U i) (U j) (hU i) (hU j)
    T f range hf hp x hx).
have [alpha [A [hA [hTA [hAU hAlpha]]]]] :=
  @current_pushforward_test_replacement_exists R h2 i j 0%N
    (U i) (U j) (hU i) (hU j) T f range hf hp beta.
have hReplacement : @is_current_pullback_test_replacement R h2 i j 0%N
    (U i) (U j) (hU i) (hU j) T f range hf beta alpha.
  exists A; by split=>//; split=>//; split.
pose B := [set x : M i | U i x /\ W (f x)].
have hB : open B := @norm_class_zero_open_preimage R (X i) (X j) (N i) (N j)
  (hN i) (hN j) (U i) W f (norm_class_continuous (hf 0%N)) hW.
have hTB : spt i T `<=` (A `&` B).
  move=> x hx; split; first exact: hTA x hx.
  split; first exact Logic.I.
  apply: hLW.
  by exists x.
rewrite -(@current_compact_total_cutoff R h2 j (U j) (hU j)
  (Push T hp) hQ beta W hW hQW hWU hOne).
rewrite (@CurrentPushforward.laws R h2 i j 0%N (U i) (U j) (hU i) (hU j)
  T f range hf hp beta alpha hReplacement).
apply: (@current_compact_total_cutoff R h2 i (U i) (hU i)
  T hT alpha (A `&` B) (openI hA hB) hTB (fun _ _=>Logic.I)).
move=> x [hxA [_ hxB]].
rewrite (hAlpha x hxA) current_whole_smooth_scalar_pullback_value.
change (zf i (coef j (tv j beta (f x))) = zf i 1).
by rewrite (hOne _ hxB) current_scalar_zero_form_inverse.
Qed.
End CurrentCompactZeroPushforwardTotal.
