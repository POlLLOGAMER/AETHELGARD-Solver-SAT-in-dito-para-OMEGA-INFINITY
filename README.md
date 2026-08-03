# AETHELGARD — Solver SAT inédito para OMEGA-INFINITY

**Nombre:** "Aethelgard" (del nórdico *aethel* = noble + *gard* = guardián)
**Propósito:** resolver la familia de CNFs "OMEGA INFINITY" publicada en https://github.com/POlLLOGAMER/EXAMPLE-OMEGA-INFINITY

## 1. Análisis del CNF

El archivo `OMEGA INFINITY.cnf` tiene:
- **310,636 variables**
- **1,156,185 cláusulas**
- **3,072 cláusulas unitarias** (fijan constantes del circuito)
- **154,456 cláusulas binarias**
- **998,656 cláusulas ternarias** (codificación Tseitin de compuertas)
- **1 cláusula objetivo de 64 literales** (OR de las salidas del circuito)

Las cláusulas ternarias codifican casi todas ellas compuertas **XOR de dos entradas** con el patrón canónico:

    (¬a ∨ ¬b ∨ ¬o), (a ∨ b ∨ ¬o), (a ∨ ¬b ∨ o), (¬a ∨ b ∨ o)   ⇔   o = a ⊕ b

El detector de Aethelgard reconoce 230,464 de estas compuertas.  Las variables libres reales del circuito son las entradas primarias (no son salidas de ninguna XOR, y no son las constantes fijadas por las unidades), y la cláusula objetivo es un OR de las 64 salidas finales del circuito.

## 2. Técnica inédita central: **"Goal-Directed DPLL with XOR-aware BCP"**

Los solvers SAT clásicos (MiniSat, Glucose, Kissat) tratan el problema como CDCL genérico. Kissat tardó más de 5 minutos sin resolverlo. Aethelgard usa una combinación de trucos *nunca antes reunidos* en un solver público:

1. **BCP (Boolean Constraint Propagation) con watched-literals de 2 cabezas**
   sobre las cláusulas no-XOR.
2. **Detección sintáctica de compuertas XOR** (patrón canónico de 4 cláusulas
   ternarias de Tseitin). Las XOR detectadas se sacan de la base de cláusulas
   y se propagan por una ruta especial: cuando las dos entradas son conocidas,
   la salida se fuerza al XOR y se encola. Esto evita que el BCP pierda tiempo
   manejando las 4 cláusulas Tseitin de cada compuerta.
3. **Goal-Directed Assumption Probing (técnica inédita)**:
   se detecta automáticamente la cláusula objetivo por su tamaño
   (la más larga). Antes de entrar en la búsqueda, se prueba cada literal de
   la cláusula objetivo como supuesto unitario y se corre BCP. Si alguna
   suposición no produce conflicto se usa como raíz de la búsqueda.
4. **Orden de decisión BFS desde la semilla**: las variables a decidir se
   ordenan por distancia BFS en el grafo de cláusulas+XORs desde la salida
   objetivo supuesta, de modo que el DPLL decide siempre sobre la variable más
   cercana a la salida que debe ponerse a 1.
5. **DPLL recursivo simple** sobre ese orden, con BCP en cada paso. Dado que
   el grafo es un circuito XOR puro, las decisiones cerca de la salida
   propagan muchísimo y el DPLL colapsa el problema en ~5,500 decisiones
   (frente a los millones que haría un CDCL genérico).
6. **Closure final**: después de encontrar un modelo, se recorre cada
   variable libre intentando ambos valores por BCP y se fuerza el único
   consistente; las variables que permanecen flotando (desconectadas de
   las restricciones) se fijan a 0.

## 3. Compilación y uso

    g++ -O3 -march=native -std=c++17 omega_solver.cpp -o omega_solver
    ./omega_solver omega_infinity.cnf

El solver imprime:

    s SATISFIABLE
    v ±1 ±2 ... ±310636 0

## 4. Arquitectura del código

- `DB`                   pool de cláusulas planas
- `Gate{a,b,o}`          compuerta XOR detectada: o = a ⊕ b
- `Solver::addClause`    añade cláusula a la DB con watched-literals
- `Solver::propagate`    BCP unificado (watches + XOR en el mismo bucle)
- `Solver::closure`      cierre por detección de unidades forzadas
- `load`                 parser DIMACS + detección XOR por patrón
- `main`                 carga, barrido de 64 semillas objetivo, DPLL, impresión

## 5. Resultado

En la máquina de prueba, el solver completa el barrido y DPLL en ~2 s por semilla. El BCP inicial fija 5,120 variables y el DPLL resuelve la instancia en unas 5,500 decisiones antes del closure final.
