# Glossary of the journal

`trace.json` is kept byte for byte, with its French field names: the fingerprints of the journal bind those bytes. The sealed acts themselves are not published; `trace.json` keeps their SHA-256 fingerprints. This glossary gives the meaning of the field names.

## Fields of `trace.json`

| French | English |
|---|---|
| `abscisses` | abscissae (real sides of the rectangle) |
| `acte_final_cree` | final act created |
| `actes_finaux` | final acts |
| `ancre` | anchor |
| `annonce` | announcement |
| `annonce_conditionnelle` | conditional announcement |
| `argument` | argument |
| `autre_copie` | other copy |
| `autre_rang` | other rank |
| `autre_rang_actes_intacts` | other rank, acts intact |
| `base_copie` | base copy |
| `bits` | bits |
| `bloc` | block |
| `bloc_stable` | stable block |
| `bornes_recomptees` | bounds recounted |
| `boule_du_compte` | ball of the count |
| `compte` | count |
| `compte_bloc` | block count |
| `compte_restant` | remaining count |
| `comptes` | counts |
| `controle_apres_annonce` | check after announcement |
| `controles_refuses` | refused checks |
| `copie` | copy |
| `copie_existe` | copy exists |
| `coupure` | prime cutoff |
| `decision` | decision |
| `degre` | degree |
| `demande` | request |
| `demande_externe` | external request |
| `demandeur` | requester |
| `donnees_de_localisation_fournies` | location data provided |
| `donneur` | donor |
| `emissions` | emissions |
| `empreinte_entree` | input fingerprint |
| `empreintes` | fingerprints |
| `empreintes_avant_controle_independant` | fingerprints before the independent check |
| `entree_commune` | common input |
| `erreur_du_jet` | error of the jet |
| `etat` | state |
| `faux_singleton` | false singleton |
| `fixe` | fixed |
| `hauteurs` | heights |
| `idee_apres_rappel` | engine state after reopening |
| `indice_copie` | copy index |
| `intervalle_du_reste` | interval of the remainder |
| `mandat` | mandate |
| `N`, `N_bas`, `N_haut` | count N(T); N at the bottom; N at the top |
| `occurrences_benies_apres` | occurrences blessed after |
| `ordre` | order |
| `programme` | program |
| `puissances_premieres` | prime powers |
| `queue_log` | log tail |
| `rang` | rank |
| `rang_absolu` | absolute rank |
| `rang_depuis_les_premiers` | rank from the primes |
| `rang_impose` | imposed rank |
| `rang_restant` | remaining rank |
| `rangs` | ranks |
| `receptions` | receptions |
| `recu` | receipt |
| `reste_demande` | remaining request |
| `rime_vers_rire` | engine-internal transfer |
| `sceau_verifie` | seal verified |
| `segments_sans_zero` | zero-free segments |
| `sha256`, `sha256_acte_final`, `sha256_annonce`, `sha256_demande` | fingerprints (of the final act, of the announcement, of the request) |
| `singleton_faux_actes_intacts` | false singleton, acts intact |
| `source`, `sources` | source, sources |
| `stable` | stable |
| `stade` | stage |
| `T` | height T |
| `temoin`, `temoins` | witness, witnesses |
| `temoin_ampute_actes_intacts` | truncated witness, acts intact |
| `temoin_deja_fixe` | witness already fixed |
| `voisin_fixe` | fixed neighbour |

## Values

| French | English |
|---|---|
| `accueillie` | admitted (the copy exists) |
| `absente` | absent |
| `demande` (text of the external request) | “Produce from the primes the designated point and the receipt of copy 0; check the request for copy 1. If possible, provide a stable block of several occurrences and the receipt of the only remaining rank.” |
